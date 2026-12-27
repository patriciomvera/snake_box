import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s18643 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659421818926) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 720654009865863182) (lf 12550791339) (lf 12550791339)) (lf 135804250415255) (lf 3375445)) (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 747678906165018644) (lf 31339638579237) (lf 31339638579237)) (lf 107598678076771388835266596) (lf 954849991481524254)) (node (node (lf 10256777031044749778950) (lf 117656200708182) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13624713411) (lf 990882088712699936) (lf 13624713411) (lf 13624713411)) (lf 8523735087) (lf 119855089664007)) (node (node (lf 1319071) (lf 990873291277369356) (lf 1319071) (lf 1319071)) (node (lf 121509793849485) (lf 120958090723376) (lf 121509793849485) (lf 121509793849485)) (lf 1720444884832141422) (lf 810734802667208734))) (node (node (node (lf 1597579) (lf 102266661453876) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 990883187016384526) (lf 130304812884133) (lf 130304812884133)) (lf 5973385241) (lf 3391845)) (node (node (lf 711647915559436422) (lf 1032316) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 127553281441812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638249672) (lf 94566926499884)) (node (node (lf 5972893717) (lf 127558583697422) (lf 5972893717) (lf 5972893717)) (node (lf 954875284611965060) (lf 7674674284960909033504) (lf 954875284611965060) (lf 954875284611965060)) (lf 2023669) (lf 95665833492508)) (node (node (lf 99517413531813) (lf 7231862344203410636812) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 127558114312252) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 981871586225799198))) (node (node (node (lf 581639) (lf 963869284760207412) (lf 581639) (lf 581639)) (node (lf 131403519221903) (lf 7674737325460087685134) (lf 131403519221903) (lf 131403519221903)) (lf 14832853205) (lf 3424627)) (node (node (lf 10805715087) (lf 1035930177333149754) (lf 10805715087) (lf 10805715087)) (node (lf 1548349) (lf 7969714098252183502870) (lf 1548349) (lf 1548349)) (lf 2056429) (lf 1089614)) (node (node (lf 14698143883) (lf 127558583877668) (lf 14698143883) (lf 14698143883)) (node (lf 5973286983) (lf 7674728328156437577760) (lf 5973286983) (lf 5973286983)) (lf 1024117) (lf 102261292744732)) (node (node (lf 1035923583082487942) (lf 120955674804236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295916691) (lf 1044949475913236548) (lf 14295916691) (lf 14295916691)) (lf 3162407) (lf 8043591158634331406380))) (node (node (node (lf 1646737) (lf 116561923440716) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 1044917586854330388) (lf 11879702673) (lf 11879702673)) (lf 14832836817) (lf 3539325)) (node (node (lf 1728659) (lf 117656200593486) (lf 1728659) (lf 1728659)) (node (lf 69823216705583) (lf 999900282412793878) (lf 69823216705583) (lf 69823216705583)) (lf 8389501029) (lf 963882479503720524)) (node (node (lf 18144022421519) (lf 15571116252) (lf 18144022421519) (lf 18144022421519)) (node (lf 5302214667) (lf 127558248300576) (lf 5302214667) (lf 5302214667)) (lf 7986798679) (lf 119855223881756)) (node (node (lf 12416589993) (lf 6124985643284297842702) (lf 12416589993) (lf 12416589993)) (lf 121510330671253) (lf 3309881) (lf 94566456344620)))) (node (node (node (node (lf 286739) (lf 11677974574) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 990879888481452046) (lf 1417261) (lf 1417261)) (lf 135804653068439) (lf 3424599)) (node (node (lf 81000834017446539126980612) (lf 14362116182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 990888684977258516) (lf 33538661720085) (lf 33538661720085)) (lf 108203214782563297027211302) (lf 86870345105438)) (node (node (lf 711652314142883974) (lf 1035947769384976474) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8338874188302428700867) (lf 747685503234785312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 202317522370640) (lf 9060728956)) (node (node (lf 2885984291) (lf 6493929530858903093260) (lf 2885984291) (lf 2885984291)) (node (lf 130306960629957) (lf 1044942877501194288) (lf 130306960629957) (lf 130306960629957)) (lf 3416479) (lf 117658348077086))) (node (node (node (lf 7158066364012550996100) (lf 12080414772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 990888684574605326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564384921) (lf 3408231)) (node (node (lf 1187857) (lf 963872580610670650) (lf 1187857) (lf 1187857)) (node (lf 12416622745) (lf 990910675210141716) (lf 12416622745) (lf 12416622745)) (lf 128108541313192) (lf 95666571952174)) (node (node (lf 10268893333) (lf 124809469149206) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 846764695037116448) (lf 56630687948871) (lf 56630687948871)) (lf 2007219) (lf 98964502642716)) (node (node (lf 810742502202318980) (lf 792710504392294412) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465169) (lf 936857579513495614) (lf 5436465169) (lf 5436465169)) (lf 3293461) (lf 954849990877544478))) (node (node (node (lf 1630343) (lf 981883683269722164) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866318) (lf 999913476015652878) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 121510666338508) (lf 3408249)) (node (node (lf 11879456909) (lf 954875279510765644) (lf 11879456909) (lf 11879456909)) (node (lf 33539064438813) (lf 6125057705276382412822) (lf 33539064438813) (lf 33539064438813)) (lf 1958091) (lf 1089636)) (node (node (lf 102265185779850) (lf 1022435875017654328) (lf 102265185779850) (lf 102265185779850)) (node (lf 13490512069) (lf 7969885240535582031904) (lf 13490512069) (lf 13490512069)) (lf 8389566565) (lf 981896874993221660)) (node (node (lf 3288670247) (lf 7674737324360576057356) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 990910678565584966) (lf 14698569923) (lf 14698569923)) (lf 3457325) (lf 11543363628))) (node (node (node (lf 7379454317793767374980) (lf 126457528238156) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 720657308400746516) (lf 1466419) (lf 1466419)) (lf 1810593) (lf 3441023)) (node (node (lf 83418980732527781374738436) (lf 8456536142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548473) (lf 120956345892886) (lf 1548473) (lf 1548473)) (lf 8389500973) (lf 117656670355534)) (node (node (lf 10805829783) (lf 6493893502061884063756) (lf 10805829783) (lf 10805829783)) (node (lf 14698504387) (lf 1044936279626022948) (lf 14698504387) (lf 14698504387)) (lf 206716105818168) (lf 6641602572536254922782)) (node (node (lf 1400875) (lf 7969660050658608447502) (lf 1400875) (lf 1400875)) (lf 9003002018649834406036) (lf 3162431) (lf 963864886713696300)))) (node (node (node (node (lf 1138821) (lf 95665833754670) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 738668408375377934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076798002144061571222) (lf 3342681)) (node (node (lf 918813498284261508) (lf 14630551642) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 990893083023835156) (lf 103915996995733) (lf 103915996995733)) (lf 135805324288167) (lf 837764097616855084)) (node (node (lf 963857191810515078) (lf 8456732772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 6789194540624220913696) (lf 55531042086981) (lf 55531042086981)) (lf 958547) (lf 810742494416699420)) (node (node (lf 12013838499) (lf 6493974566855176880140) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1044949474571059248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211529) (lf 10604216350))) (node (node (node (lf 565253) (lf 837768495059386420) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 999902480899211278) (lf 1433647) (lf 1433647)) (lf 190223699632210) (lf 3457387)) (node (node (lf 5435957263) (lf 954865382295502906) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487979) (lf 127558248202260) (lf 33539064487979) (lf 33539064487979)) (lf 892971) (lf 12080685108)) (node (node (lf 10805780629) (lf 1022413883174158368) (lf 10805780629) (lf 10805780629)) (node (lf 127007083520195) (lf 882793492458749984) (lf 127007083520195) (lf 127007083520195)) (lf 2023603) (lf 14227767324)) (node (node (lf 10847144904496058220550) (lf 1044931879968833548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912656949392) (lf 122059749982270) (lf 114912656949392) (lf 114912656949392)) (lf 3490077) (lf 981871588507598878))) (node (node (node (lf 79791760605869320014184452) (lf 12482887738) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719405) (lf 127558248153102) (lf 3288719405) (lf 3288719405)) (lf 122610245099679) (lf 3187075)) (node (node (lf 1204243) (lf 963882478899740748) (lf 1204243) (lf 1204243)) (node (lf 68723570810925) (lf 7231871356900223533078) (lf 68723570810925) (lf 68723570810925)) (lf 2056395) (lf 1032199)) (node (node (lf 119859250872458) (lf 124809469542470) (lf 119859250872458) (lf 119859250872458)) (node (lf 14027399365) (lf 990906277968871456) (lf 14027399365) (lf 14027399365)) (lf 16443416757) (lf 6711525404)) (node (node (lf 3825606697) (lf 990906276626694156) (lf 3825606697) (lf 3825606697)) (node (lf 12544308436063486623812) (lf 1044953874765119568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260721) (lf 11543756844))) (node (node (node (lf 1155211) (lf 14362001486) (lf 1155211) (lf 1155211)) (node (lf 11289668610479358230546) (lf 7969714097152671875092) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 999920078052524192) (lf 1089564)) (node (node (lf 810731505810817156) (lf 981901275321548884) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515681) (lf 999907978994302998) (lf 1515681) (lf 1515681)) (lf 1957999) (lf 8456355847)) (node (node (lf 14966579351) (lf 7969633027961332547596) (lf 14966579351) (lf 14966579351)) (node (lf 44535388872717) (lf 1044931881713664038) (lf 44535388872717) (lf 44535388872717)) (lf 1007707) (lf 774706005782396958)) (node (node (lf 3959775267) (lf 6936651389728249266190) (lf 3959775267) (lf 3959775267)) (lf 1761367) (lf 3293509) (lf 98967723868206)))) (node (node (node (node (lf 1204359) (lf 963865986091106350) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 6494001589552452780046) (lf 103915460059277) (lf 103915460059277)) (lf 1777753) (lf 3490139)) (node (node (lf 81604190059559036492267526) (lf 1015908) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 1044938477575569428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394278) (lf 963864887183458348)) (node (node (lf 3825410071) (lf 1022405085873045518) (lf 3825410071) (lf 3825410071)) (node (lf 7822338331541218279556) (lf 990888685782564896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091) (lf 981879282806915100)) (node (node (lf 55528894341157) (lf 999887087601975308) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898083468) (lf 127558248497208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217) (lf 918821190637289502))) (node (node (node (lf 1613957) (lf 98964502855732) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 127552878788622) (lf 34637770711055) (lf 34637770711055)) (lf 14832853203) (lf 3441009)) (node (node (lf 3288604689) (lf 963872583295090746) (lf 3288604689) (lf 3288604689)) (node (lf 11585104750433446281258) (lf 6936696430122569564182) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 614443) (lf 981883683873701940)) (node (node (lf 7969822190145161576596) (lf 120957017284640) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035937878814244998) (lf 120957016981536) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1859763) (lf 15435874332)) (node (node (lf 127005338427555) (lf 990895281510252556) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107619411) (lf 7674737355146901635140) (lf 6107619411) (lf 6107619411)) (lf 3277089) (lf 95669054717996))) (node (node (node (lf 1646727) (lf 12483067962) (lf 1646727) (lf 1646727)) (node (lf 3288702993) (lf 675621312126959636) (lf 3288702993) (lf 3288702993)) (lf 14967087265) (lf 3416479)) (node (node (lf 12013707411) (lf 116556688949326) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 7674638250666331865110) (lf 12685107373) (lf 12685107373)) (lf 893029) (lf 102263507894330)) (node (node (lf 33537050976269) (lf 120960775381080) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 999917875270189088) (lf 1663051) (lf 1663051)) (lf 974951) (lf 116556688949276)) (node (node (lf 15637749927) (lf 122060555780108) (lf 15637749927) (lf 15637749927)) (node (lf 121510599237829) (lf 127558114541656) (lf 121510599237829) (lf 121510599237829)) (lf 3178809) (lf 918828890439909420))) (node (node (node (lf 11476787339) (lf 1032270) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 6789140490831622602772) (lf 12550824099) (lf 12550824099)) (lf 1859779) (lf 8926511132)) (node (node (lf 1237015) (lf 8486484176279750525014) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 6493992592248802672672) (lf 4765294659) (lf 4765294659)) (lf 909359) (lf 117656200593413)) (node (node (lf 10625473221738958618640) (lf 5903624713299868942348) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12249124496039062568972) (lf 122056931262502) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1711436586065756268) (lf 7895990176750040891422)) (node (node (lf 11611234467) (lf 6125039686479826386958) (lf 11611234467) (lf 11611234467)) (lf 119311441748119) (lf 3457357) (lf 102266258800686))))) (node (node (node (node (node (lf 155655) (lf 119858445107246) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 7305631307199385174030) (lf 12550758563) (lf 12550758563)) (lf 122609976631447) (lf 3424597)) (node (node (lf 42334217805837) (lf 14228095060) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 990883187419037716) (lf 33538930286629) (lf 33538930286629)) (lf 1892455) (lf 963857190736281630)) (node (node (lf 118207768879251) (lf 1035945570495938646) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 999889287967440928) (lf 14161584323) (lf 14161584323)) (lf 7449731119) (lf 119855223881735)) (node (node (lf 1319057) (lf 999880490532110348) (lf 1319057) (lf 1319057)) (node (lf 121510062301381) (lf 122057602351152) (lf 121510062301381) (lf 121510062301381)) (lf 14093884496544902529086) (lf 102265185058846))) (node (node (node (lf 1335443) (lf 112162266251316) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 999890386271125518) (lf 130304812884109) (lf 130304812884109)) (lf 12691760790363645214744) (lf 3424613)) (node (node (lf 783705509597364358) (lf 918836586887086138) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 990900779605344276) (lf 1515577) (lf 1515577)) (lf 15638249640) (lf 810743599364210734)) (node (node (lf 3825475609) (lf 1022405086275698708) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 7969822190140798730272) (lf 1630279) (lf 1630279)) (lf 2056437) (lf 12080021532)) (node (node (lf 6641602578041397330052) (lf 747674508118507532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523156041) (lf 127558248529980) (lf 44535523156041) (lf 44535523156041)) (lf 3293455) (lf 86869740732446))) (node (node (node (lf 1171591) (lf 981883681524891700) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 7969885230639977381902) (lf 131403384938639) (lf 131403384938639)) (lf 14832853197) (lf 3473779)) (node (node (lf 11879456911) (lf 102263038115898) (lf 11879456911) (lf 11879456911)) (node (lf 33539064504365) (lf 990879889018322966) (lf 33539064504365) (lf 33539064504365)) (lf 1941707) (lf 14228168788)) (node (node (lf 14698373279) (lf 127558583894054) (lf 14698373279) (lf 14698373279)) (node (lf 5436416069) (lf 7969876233336327274528) (lf 5436416069) (lf 5436416069)) (lf 958565) (lf 102262903357468)) (node (node (lf 1035923583015338118) (lf 122055186432012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 1044953873959813188) (lf 14698602707) (lf 14698602707)) (lf 3260711) (lf 810742499248603180))) (node (node (node (lf 1384601) (lf 117661435084876) (lf 1384601) (lf 1384601)) (node (lf 11879686313) (lf 6125039689778361270292) (lf 11879686313) (lf 11879686313)) (lf 1810649) (lf 3359103)) (node (node (lf 1220629) (lf 119855089664078) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 846759197478977558) (lf 69823216705567) (lf 69823216705567)) (lf 7315693645) (lf 981896877879017548)) (node (node (lf 34636831121431) (lf 15571116254) (lf 34636831121431) (lf 34636831121431)) (node (lf 13758980291) (lf 7674638258362913259556) (lf 13758980291) (lf 13758980291)) (lf 16577781975) (lf 8322318364)) (node (node (lf 15637815465) (lf 6493920524759159963662) (lf 15637815465) (lf 15637815465)) (lf 134704470204565) (lf 3359035) (lf 954857687458938924)))) (node (node (node (node (lf 548883) (lf 837765196524503086) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 999887087736193038) (lf 26941055131685) (lf 26941055131685)) (lf 135804116066455) (lf 3227993)) (node (node (lf 112711552835723) (lf 126458199326806) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 999895884231999508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 131407277777095) (lf 86870479323166)) (node (node (lf 7895918115861830975622) (lf 1035947769519194202) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 7969741125347505913888) (lf 1613893) (lf 1613893)) (lf 202317522370608) (lf 10603446300)) (node (node (lf 3422855203) (lf 990874390789013516) (lf 3422855203) (lf 3422855203)) (node (lf 121509793800333) (lf 990900781484392496) (lf 121509793800333) (lf 121509793800333)) (lf 3514795) (lf 119857371365406))) (node (node (node (lf 106501) (lf 12080611380) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 999895883829346318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564368585) (lf 3424615)) (node (node (lf 1140973581) (lf 102261292908602) (lf 1140973581) (lf 1140973581)) (node (lf 101716906541208) (lf 999917874464882708) (lf 101716906541208) (lf 101716906541208)) (lf 15638003880) (lf 954858787440328750)) (node (node (lf 10805780631) (lf 127558583762966) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 990895282852429856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056439) (lf 12482723868)) (node (node (lf 1368103) (lf 7674638245168773726220) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 120959567183934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162391) (lf 963857189998084126))) (node (node (node (lf 598023) (lf 1035926878798266420) (lf 598023) (lf 598023)) (node (lf 1071953480082833550) (lf 1044949472289357838) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14967070935) (lf 3424633)) (node (node (lf 14026940557) (lf 954875279644983372) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860077) (lf 738672806421889046) (lf 68723570860077) (lf 68723570860077)) (lf 1958059) (lf 1089660)) (node (node (lf 119857371824266) (lf 127558584041528) (lf 119857371824266) (lf 119857371824266)) (node (lf 14027399367) (lf 990900780410650656) (lf 14027399367) (lf 14027399367)) (lf 8389566549) (lf 112158508154908)) (node (node (lf 3825541159) (lf 7969885229540465754124) (lf 3825541159) (lf 3825541159)) (node (lf 1744981) (lf 999917877820325958) (lf 1744981) (lf 1744981)) (lf 3522861) (lf 117659287601196))) (node (node (node (lf 1138699) (lf 13691224140) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 7231844334202947633172) (lf 3959857203) (lf 3959857203)) (lf 1777873) (lf 3473791)) (node (node (lf 83418980840614172431630340) (lf 126452293746766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548465) (lf 122055857520662) (lf 1548465) (lf 1548465)) (lf 7315497005) (lf 117656804573262)) (node (node (lf 10805829775) (lf 6789041407241773760524) (lf 10805829775) (lf 10805829775)) (node (lf 14698504331) (lf 990895283120865316) (lf 14698504331) (lf 14698504331)) (lf 206715971371064) (lf 94568603549726)) (node (node (lf 3154485291) (lf 990873291411587086) (lf 3154485291) (lf 3154485291)) (lf 9002984002601856041108) (lf 3277119) (lf 981879285088993324)))) (node (node (node (node (lf 1204357) (lf 95665967972398) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 7305649321597894688782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 9076770979996205891734) (lf 3359067)) (node (node (lf 918828891447050372) (lf 14630748250) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 1044936278552281108) (lf 103916265447589) (lf 103916265447589)) (lf 128108608413863) (lf 94566926106668)) (node (node (lf 1253401) (lf 126452293927014) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 792721499508572192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 958515) (lf 11543085084)) (node (node (lf 12013854883) (lf 7674566187574735667212) (lf 12013854883) (lf 12013854883)) (node (lf 8707800064226900869260) (lf 990895284463042616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227913) (lf 10604232734))) (node (node (node (lf 1155205) (lf 837768495193604148) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 936826793187852302) (lf 34637904994343) (lf 34637904994343)) (lf 190223699632202) (lf 3285391)) (node (node (lf 2214731789) (lf 954865384040333370) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 6125039690877872898070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 909387) (lf 837768495663366196)) (node (node (lf 12416393365) (lf 1022418281220735008) (lf 12416393365) (lf 12416393365)) (node (lf 127008023060679) (lf 891800691847708704) (lf 127008023060679) (lf 127008023060679)) (lf 2056403) (lf 14362001436)) (node (node (lf 96218610196643) (lf 7969822179145682452492) (lf 96218610196643) (lf 96218610196643)) (node (lf 1728595) (lf 127557308121150) (lf 1728595) (lf 1728595)) (lf 3178785) (lf 981871588641816606))) (node (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 5903633724897170210836) (lf 3288719401) (lf 3288719401)) (lf 122610177982622) (lf 3219847)) (node (node (lf 1543675923) (lf 981896877409255500) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810909) (lf 7674593214670058078230) (lf 68723570810909) (lf 68723570810909)) (lf 2056363) (lf 918836587491065914)) (node (node (lf 18143888187405) (lf 127558584156230) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 999913477223612448) (lf 14564270277) (lf 14564270277)) (lf 16443408564) (lf 8322138140)) (node (node (lf 11342766245) (lf 999913475881435148) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063486623764) (lf 122060556337232) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309873) (lf 837764097012875308))) (node (node (node (lf 11476770955) (lf 14630469710) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 990879888884105236) (lf 12550840499) (lf 12550840499)) (lf 827491) (lf 229383)) (node (node (lf 954846693886673028) (lf 981901275455766612) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1450145) (lf 999913476552523798) (lf 1450145) (lf 1450145)) (lf 909415) (lf 9060728910)) (node (node (lf 14966579343) (lf 990869992742436876) (lf 14966579343) (lf 14966579343)) (node (lf 59928820162573) (lf 1044936279760240678) (lf 59928820162573) (lf 59928820162573)) (lf 1007675) (lf 6641611579735509680158)) (node (node (lf 3959775243) (lf 990874390923231246) (lf 3959775243) (lf 3959775243)) (lf 48934106587207) (lf 3342661) (lf 6862999539014284247086)))) (node (node (node (node (lf 1597575) (lf 963865986225324078) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 6789149494732342476814) (lf 97318390243469) (lf 97318390243469)) (lf 5973401685) (lf 3318163)) (node (node (lf 81605370723237347941498886) (lf 1032292) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 936830091722735636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8781695141208057757862) (lf 981879285692973100)) (node (node (lf 5972893719) (lf 1022408384407977998) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 999895885037305888) (lf 918844288368394372) (lf 918844288368394372)) (lf 811059) (lf 94566321848348)) (node (node (lf 88253503491431971867082756) (lf 1044923083875680268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535523139655) (lf 120958896029756) (lf 44535523139655) (lf 44535523139655)) (lf 3195149) (lf 918821193724297246))) (node (node (node (lf 122887) (lf 954862085371232308) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 7305793436785970806798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832853195) (lf 3457393)) (node (node (lf 5436088337) (lf 981886981670387770) (lf 5436088337) (lf 5436088337)) (node (lf 12685107379) (lf 720658407912374294) (lf 12685107379) (lf 12685107379)) (lf 109412288176133264657432618) (lf 98964972994612)) (node (node (lf 12550660243) (lf 124809335013408) (lf 12550660243) (lf 12550660243)) (node (lf 1646665) (lf 122056528609312) (lf 1646665) (lf 1646665)) (lf 1728691) (lf 1015836)) (node (node (lf 783718705347707014) (lf 999902480764993548) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430150867) (lf 999907982081310788) (lf 14430150867) (lf 14430150867)) (lf 3178789) (lf 783720901484331052))) (node (node (node (lf 1253509) (lf 12483264570) (lf 1253509) (lf 1253509)) (node (lf 11215841098488869093392) (lf 7969669061156398088212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1827033) (lf 3441021)) (node (node (lf 14161191059) (lf 981902372551442510) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 7969786155846221561878) (lf 12685058221) (lf 12685058221)) (lf 1024109) (lf 112159112151116)) (node (node (lf 1279055281669775372) (lf 124809469689944) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 5302231115) (lf 1044953871543894048) (lf 5302231115) (lf 5302231115)) (lf 974935) (lf 117656066375708)) (node (node (lf 11879653541) (lf 127558113918988) (lf 11879653541) (lf 11879653541)) (node (lf 134705007239381) (lf 127558248759384) (lf 134705007239381) (lf 134705007239381)) (lf 3211577) (lf 963864884029276204))) (node (node (node (lf 13624270987) (lf 117661971955796) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 7231862348601457147924) (lf 12550824083) (lf 12550824083)) (lf 1859747) (lf 783713205641134110)) (node (node (lf 10256524826167014998022) (lf 981902374833176662) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 6789140497428692369440) (lf 5033746499) (lf 5033746499)) (lf 8523735143) (lf 117656200593415)) (node (node (lf 1297054836638023696) (lf 6051198665889813790732) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 114912724082885) (lf 7674674293757002055728) (lf 114912724082885) (lf 114912724082885)) (lf 14020088513050675347516) (lf 783713204902936606)) (node (node (lf 12550774955) (lf 6493974567954688507918) (lf 12550774955) (lf 12550774955)) (lf 122610110881991) (lf 3457359) (lf 112161863598126))))) (node (node (node (node (node (lf 286727) (lf 11677761582) (lf 286727) (lf 286727)) (node (lf 12550758539) (lf 7674566188674247294990) (lf 12550758539) (lf 12550758539)) (lf 118211661586583) (lf 3473749)) (node (node (lf 80999653353768227677749252) (lf 14228111444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 792714902438805524) (lf 33538930286613) (lf 33538930286613)) (lf 13208400242012121219142) (lf 981871589245796382)) (node (node (lf 118208171548823) (lf 117656200904790) (lf 118208171548823) (lf 118208171548823)) (node (lf 13624729795) (lf 1044925284241145888) (lf 13624729795) (lf 13624729795)) (lf 16040911023) (lf 126452293746695)) (node (node (lf 1335331) (lf 1044916486805815308) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 7674728336952530599984) (lf 130306155323589) (lf 130306155323589)) (lf 1720444884832075838) (lf 112160789856286))) (node (node (node (lf 1597587) (lf 12080234548) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 7305703364793423233038) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14564384981) (lf 3457381)) (node (node (lf 783713206245908614) (lf 918836587021303866) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1405154423310975000) (lf 990906277163565076) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 128108541313192) (lf 11678031918)) (node (node (lf 5972959257) (lf 120956211978260) (lf 5972959257) (lf 5972959257)) (node (lf 56630151028807) (lf 990893083829141536) (lf 56630151028807) (lf 56630151028807)) (lf 2007267) (lf 837768490630152220)) (node (node (lf 774711505958748292) (lf 990883186882166796) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436465229) (lf 936856480001851454) (lf 5436465229) (lf 5436465229)) (lf 3326223) (lf 86869874950174))) (node (node (node (lf 1237127) (lf 8486484157588052852788) (lf 1237127) (lf 1237127)) (node (lf 792729753094504590) (lf 999907978457432078) (lf 792729753094504590) (lf 792729753094504590)) (lf 121510733455565) (lf 3252619)) (node (node (lf 14026940559) (lf 112158508171340) (lf 14026940559) (lf 14026940559)) (node (lf 33539064504349) (lf 999887088273063958) (lf 33539064504349) (lf 33539064504349)) (lf 1941675) (lf 14362402902)) (node (node (lf 14698373267) (lf 138003474677808) (lf 14698373267) (lf 14698373267)) (node (lf 5973286981) (lf 1044942876427452448) (lf 5973286981) (lf 5973286981)) (lf 958549) (lf 102263037575196)) (node (node (lf 1384489) (lf 127552744570892) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 127558114377796) (lf 14430134467) (lf 14430134467)) (lf 3309863) (lf 810742499382820908))) (node (node (node (lf 1646745) (lf 119860458373196) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 6493974571253223391252) (lf 11879686289) (lf 11879686289)) (lf 1810641) (lf 3383707)) (node (node (lf 46732801187861) (lf 119855223881806) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216607263) (lf 999902481436082198) (lf 69823216607263) (lf 69823216607263)) (lf 7315693613) (lf 112159112331340)) (node (node (lf 34636831121423) (lf 5903597691702104670220) (lf 34636831121423) (lf 34636831121423)) (node (lf 14698520779) (lf 1044931881579446308) (lf 14698520779) (lf 14698520779)) (lf 16577773782) (lf 8456536092)) (node (node (lf 15637881001) (lf 6789068429939049660430) (lf 15637881001) (lf 15637881001)) (lf 9003002018649834406084) (lf 3391803) (lf 8043744281021662281772)))) (node (node (node (node (lf 548899) (lf 918829989817319470) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 1044923084009897998) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002144061571270) (lf 3277145)) (node (node (lf 112711552868493) (lf 14362312790) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 1044931880505704468) (lf 101716973740197) (lf 101716973740197)) (lf 131407277777063) (lf 810742499852582956)) (node (node (lf 963853893275631750) (lf 119855224160346) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042021443) (lf 990883188224344096) (lf 55531042021443) (lf 55531042021443)) (lf 1657385143260282928) (lf 86869740339228)) (node (node (lf 11208532131) (lf 999881590043754508) (lf 11208532131) (lf 11208532131)) (node (lf 130306960629901) (lf 7969930285327948841008) (lf 130306960629901) (lf 130306960629901)) (lf 3383707) (lf 10604019742))) (node (node (node (lf 172037) (lf 12080627764) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 828740400922951694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14564368537) (lf 3457383)) (node (node (lf 2214731791) (lf 102262903521338) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 122060555845652) (lf 1531963) (lf 1531963)) (lf 909421) (lf 95666437914670)) (node (node (lf 12416393367) (lf 1022407286104293408) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821735768226848774) (lf 999902482107170848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023651) (lf 13690830876)) (node (node (lf 56628003282983) (lf 990888684440387596) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027432137) (lf 122059078811710) (lf 14027432137) (lf 14027432137)) (lf 3211543) (lf 963857190132301854))) (node (node (node (lf 335889) (lf 98964503232564) (lf 335889) (lf 335889)) (node (lf 1071952929991475342) (lf 999917874062229518) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14967070879) (lf 3449251)) (node (node (lf 14027202705) (lf 8043744298613848326220) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860061) (lf 999889287296352278) (lf 68723570860061) (lf 68723570860061)) (lf 1859787) (lf 1106044)) (node (node (lf 119859250970770) (lf 127558584074300) (lf 119859250970770) (lf 119859250970770)) (node (lf 14564270279) (lf 1044943975939096608) (lf 14564270279) (lf 14564270279)) (lf 8389566517) (lf 112158642372636)) (node (node (lf 3288670245) (lf 990900779068473356) (lf 3288670245) (lf 3288670245)) (node (lf 48933972369477) (lf 122060556255302) (lf 48933972369477) (lf 48933972369477)) (lf 3457327) (lf 11543543852))) (node (node (node (lf 1006739467) (lf 13691240524) (lf 1006739467) (lf 1006739467)) (node (lf 3959840803) (lf 7305631310497920057364) (lf 3959840803) (lf 3959840803)) (lf 1777825) (lf 3506559)) (node (node (lf 117110136283283) (lf 8456732750) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548449) (lf 127553415659542) (lf 1548449) (lf 1548449)) (lf 15906480301) (lf 8322138119)) (node (node (lf 14966595743) (lf 639588117061419020) (lf 14966595743) (lf 14966595743)) (node (lf 981896882577490058) (lf 990888686185218086) (lf 981896882577490058) (lf 981896882577490058)) (lf 1024123) (lf 774706002561171486)) (node (node (lf 3959791659) (lf 999880490666328078) (lf 3959791659) (lf 3959791659)) (lf 9003002017000365523092) (lf 3350935) (lf 981879285223211052)))) (node (node (node (node (lf 1597573) (lf 954858786836348974) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 999889286759481358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 9076798002144061472918) (lf 3391835)) (node (node (lf 918828891648401540) (lf 14630764634) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 990895282047123476) (lf 101716973625493) (lf 101716973625493)) (lf 131407143297191) (lf 94567060324396)) (node (node (lf 1677910037) (lf 1022405085738827788) (lf 1677910037) (lf 1677910037)) (node (lf 117111747289283) (lf 7674638256163890004000) (lf 117111747289283) (lf 117111747289283)) (lf 974931) (lf 837764092583575580)) (node (node (lf 8338730055520019054755) (lf 7969714092754625363980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 122058139222072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260681) (lf 837756400431480862))) (node (node (node (lf 1220741) (lf 918833288486420532) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 120955809021966) (lf 26941189316623) (lf 26941189316623)) (lf 1558312547387064394) (lf 3375473)) (node (node (lf 3288473613) (lf 8043744288718243676218) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751533025091634) (lf 6493974572352735019030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 909355) (lf 954862085975212084)) (node (node (lf 14563877013) (lf 1022431475360464928) (lf 14563877013) (lf 14563877013)) (node (lf 127008023044291) (lf 936836688792502304) (lf 127008023044291) (lf 127008023044291)) (lf 2056371) (lf 14630469660)) (node (node (lf 127004935774371) (lf 990893082486964236) (lf 127004935774371) (lf 127004935774371)) (node (lf 5839167571) (lf 122060286918718) (lf 5839167571) (lf 5839167571)) (lf 3211553) (lf 86869875130398))) (node (node (node (lf 1253511) (lf 117660227125306) (lf 1253511) (lf 1253511)) (node (lf 3288719377) (lf 6493929535256949604372) (lf 3288719377) (lf 3288719377)) (lf 14967087321) (lf 3375485)) (node (node (lf 10134659219) (lf 112158642765900) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 999890386807996438) (lf 68723570745373) (lf 68723570745373)) (lf 1663147) (lf 963872583764852794)) (node (node (lf 33537319477269) (lf 124809469624400) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012101) (lf 1044949473497317408) (lf 15638012101) (lf 15638012101)) (lf 2023543) (lf 8456355868)) (node (node (lf 11879653543) (lf 1044949472155140108) (lf 11879653543) (lf 11879653543)) (node (lf 12544308434414017740820) (lf 127558114476112) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227955) (lf 837764097147093036))) (node (node (node (lf 13624254603) (lf 819278) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 999887088138846228) (lf 12148170915) (lf 12148170915)) (lf 843875) (lf 1105948)) (node (node (lf 954862087049461892) (lf 1035944470984310868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103366442483872) (lf 122060555862038) (lf 103366442483872) (lf 103366442483872)) (lf 1040495) (lf 981901276059746388)) (node (node (lf 999887088878010510) (lf 999877191997177868) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12249124497688531386436) (lf 936839987327385638) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056411) (lf 95668115193886)) (node (node (lf 90067113590792198824411146) (lf 999881590177972238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48934106488855) (lf 3227975) (lf 810743595673223214)))) (node (node (node (node (lf 1204363) (lf 981880384600621102) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 7305658328797149446158) (lf 130304007577765) (lf 130304007577765)) (lf 5973401625) (lf 3514795)) (node (node (lf 81605370723245044590043142) (lf 15436054630) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002839869819446395028) (lf 120956211675156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076843046387410583718) (lf 94566926286892)) (node (node (lf 2214797333) (lf 1022413881966198798) (lf 2214797333) (lf 2214797333)) (node (lf 954873085387358340) (lf 1044931881311010848) (lf 954873085387358340) (lf 954873085387358340)) (lf 679987) (lf 94566456066076)) (node (node (lf 95119098552483) (lf 6789140486433576091660) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535523106831) (lf 122058407657532) (lf 44535523106831) (lf 44535523106831)) (lf 3162383) (lf 918821193858514974))) (node (node (node (lf 188423) (lf 954862085505450036) (lf 188423) (lf 188423)) (node (lf 91277957943849737030778894) (lf 999906878945787918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14967070923) (lf 3482023)) (node (node (lf 5436219409) (lf 981886981804605498) (lf 5436219409) (lf 5436219409)) (node (lf 12685107371) (lf 7231844335302459260950) (lf 12685107371) (lf 12685107371)) (lf 1958125) (lf 12483338298)) (node (node (lf 14698143891) (lf 124809469231136) (lf 14698143891) (lf 14698143891)) (node (lf 4899528773) (lf 127554086748192) (lf 4899528773) (lf 4899528773)) (lf 9224480056518695862450) (lf 1032220)) (node (node (lf 8486285992611741450374) (lf 1044938477038698508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698586323) (lf 1044943978355015748) (lf 14698586323) (lf 14698586323)) (lf 3195173) (lf 6862999537914772619308))) (node (node (node (lf 1253521) (lf 12483280954) (lf 1253521) (lf 1253521)) (node (lf 11879702701) (lf 990874391325884436) (lf 11879702701) (lf 11879702701)) (lf 1827025) (lf 3473789)) (node (node (lf 1237139) (lf 117654455763022) (lf 1237139) (lf 1237139)) (node (lf 103916332548268) (lf 999895884366217238) (lf 103916332548268) (lf 103916332548268)) (lf 893005) (lf 112159246368844)) (node (node (lf 1279055281468375052) (lf 127558584303704) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 6107537483) (lf 122060555943968) (lf 6107537483) (lf 6107537483)) (lf 8523800679) (lf 117656200593436)) (node (node (lf 12416524453) (lf 5534689832924518449166) (lf 12416524453) (lf 12416524453)) (node (lf 134704738771093) (lf 15571075292) (lf 134704738771093) (lf 134704738771093)) (lf 3227961) (lf 981879282807193644))) (node (node (node (lf 1400971) (lf 119860995244116) (lf 1400971) (lf 1400971)) (node (lf 837768498751226002) (lf 990882087907393556) (lf 837768498751226002) (lf 837768498751226002)) (lf 13134604257418382426180) (lf 10604290078)) (node (node (lf 84023517438318590189256710) (lf 981902374967394390) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 738678303980027936) (lf 5570617411) (lf 5570617411)) (lf 7449927759) (lf 119855693725786)) (node (node (lf 1297054836503805968) (lf 7231790286609372577804) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 114912724082829) (lf 1044936280431329328) (lf 114912724082829) (lf 114912724082829)) (lf 1711436586065756220) (lf 98966650126366)) (node (node (lf 11611234443) (lf 6789122473134578204686) (lf 11611234443) (lf 11611234443)) (lf 135804653084887) (lf 3244369) (lf 11677581358))))) (node (node (node (node (node (lf 155659) (lf 11677958190) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 7969714093854136991758) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122609976533143) (lf 3490133)) (node (node (lf 81000833945388945089052676) (lf 119861129461846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 7674638249566820237332) (lf 31339638464533) (lf 31339638464533)) (lf 13208400242012121219110) (lf 86870479306782)) (node (node (lf 118208171532435) (lf 119855089746010) (lf 118208171532435) (lf 118208171532435)) (node (lf 14161600707) (lf 6494001599448057430048) (lf 14161600707) (lf 14161600707)) (lf 16040902830) (lf 8926511228)) (node (node (lf 2617548835) (lf 6124994649384040972300) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 7969876242132420296752) (lf 121510062301325) (lf 121510062301325)) (lf 3162371) (lf 10603839518))) (node (node (node (lf 1597603) (lf 117659824472116) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 7674638246268285353998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564384969) (lf 3359079)) (node (node (lf 783713206178758790) (lf 954865381221711930) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416622761) (lf 999913476418306068) (lf 12416622761) (lf 12416622761)) (lf 128108541313192) (lf 918829990421299246)) (node (node (lf 5973155865) (lf 127558583746580) (lf 5973155865) (lf 5973155865)) (node (lf 56630687899719) (lf 1044936279357587488) (lf 56630687899719) (lf 56630687899719)) (lf 2007251) (lf 98964368424988)) (node (node (lf 810740302977712260) (lf 6789194529629104635916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436465225) (lf 972885277557686334) (lf 5436465225) (lf 5436465225)) (lf 3195157) (lf 954849990743326750))) (node (node (node (lf 1368199) (lf 981883683135504436) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866342) (lf 1044943974731137038) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 14832804045) (lf 3375481)) (node (node (lf 10805715085) (lf 112158642389068) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860085) (lf 1044923084546768918) (lf 68723570860085) (lf 68723570860085)) (lf 1958115) (lf 14630821978)) (node (node (lf 14698373259) (lf 127558583975984) (lf 14698373259) (lf 14698373259)) (node (lf 5973352521) (lf 7674737335355692335136) (lf 5973352521) (lf 5973352521)) (lf 958517) (lf 112155421147164)) (node (node (lf 2751782949) (lf 1044942875085275148) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 1044949476047454278) (lf 14430134419) (lf 14430134419)) (lf 3195179) (lf 102266124582956))) (node (node (node (lf 1646761) (lf 13691027532) (lf 1646761) (lf 1646761)) (node (lf 797232803100295312) (lf 6789122476433113088020) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832771233) (lf 3408255)) (node (node (lf 83417800140907063963435012) (lf 8322318414) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1432179320012783646) (lf 936831191234363414) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 8389501005) (lf 112159112527948)) (node (node (lf 34636696838159) (lf 6124958620587021942796) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758980235) (lf 990893084097576996) (lf 13758980235) (lf 13758980235)) (lf 206716105818200) (lf 8456732700)) (node (node (lf 8560118009301034123428) (lf 666610814337318926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8117540287063797563540) (lf 3506491) (lf 963864886579478572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981880382318821422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 6125057700878335901710) (lf 26941055082509) (lf 26941055082509)) (lf 8191327264458147414166) (lf 3293529)) (node (node (lf 774698310208405636) (lf 14362329174) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740181) (lf 7969822183543728963604) (lf 101716973740181) (lf 101716973740181)) (lf 135805324288199) (lf 11543814188)) (node (node (lf 963857191877664902) (lf 126452293746788) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 55531042054213) (lf 1044926383752790048) (lf 55531042054213) (lf 55531042054213)) (lf 974965) (lf 86869874556956)) (node (node (lf 11476967587) (lf 1044917586317459468) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 990906279042613296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178761) (lf 126454441230366))) (node (node (node (lf 303109) (lf 837768491972378676) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 846754799432466446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1558312547387064394) (lf 3359083)) (node (node (lf 3288473615) (lf 102263037739066) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399027) (lf 127558113984532) (lf 34638710399027) (lf 34638710399027)) (lf 893003) (lf 95666438127662)) (node (node (lf 14563877015) (lf 1022408385615937568) (lf 14563877015) (lf 14563877015)) (node (lf 118210990497987) (lf 1044938478380875808) (lf 118210990497987) (lf 118210990497987)) (lf 2023635) (lf 639004)) (node (node (lf 10846892702916925472774) (lf 999895883695128588) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027432081) (lf 120960238354494) (lf 14027432081) (lf 14027432081)) (lf 3293463) (lf 981871586896986142))) (node (node (node (lf 335897) (lf 112162668904506) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 122060555796494) (lf 1450033) (lf 1450033)) (lf 14967038111) (lf 3473785)) (node (node (lf 7674638256168252850316) (lf 963882478765523020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661785629) (lf 6494001593950499291158) (lf 33538661785629) (lf 33538661785629)) (lf 1859755) (lf 1089662)) (node (node (lf 119859250970762) (lf 127558584139844) (lf 119859250970762) (lf 119859250970762)) (node (lf 15638012103) (lf 7969930276531855818784) (lf 15638012103) (lf 15638012103)) (lf 7852564533) (lf 116553870327836)) (node (node (lf 3825541157) (lf 7969930265536739541004) (lf 3825541157) (lf 3825541157)) (node (lf 48933972254741) (lf 999917878491414608) (lf 48933972254741) (lf 48933972254741)) (lf 3244337) (lf 11543740460))) (node (node (node (lf 9597722763) (lf 14227767374) (lf 9597722763) (lf 9597722763)) (node (lf 3959840787) (lf 7674566191972782178324) (lf 3959840787) (lf 3959840787)) (lf 1712289) (lf 229381)) (node (node (lf 117110136316053) (lf 963886876812034132) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515697) (lf 7969876227838769135638) (lf 1515697) (lf 1515697)) (lf 15906472108) (lf 8456355845)) (node (node (lf 10671546511) (lf 7305550241306580729868) (lf 10671546511) (lf 10671546511)) (node (lf 1679437) (lf 999895885439959078) (lf 1679437) (lf 1679437)) (lf 1040507) (lf 774706005648179230)) (node (node (lf 3959808043) (lf 6789077437138304417806) (lf 3959808043) (lf 3959808043)) (lf 9003002018649834291348) (lf 3547567) (lf 94566456721452)))) (node (node (node (node (lf 1138823) (lf 954858786970566702) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 1044925283033186318) (lf 103915460059301) (lf 103915460059301)) (lf 9076798001593970114710) (lf 3473755)) (node (node (lf 43433863667727) (lf 15435874404) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 999902481301864468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076870068535266394310) (lf 954857687928700972)) (node (node (lf 2214797335) (lf 127558583681036) (lf 2214797335) (lf 2214797335)) (node (lf 117111747322053) (lf 7969786161343779700768) (lf 117111747322053) (lf 117111747322053)) (lf 974899) (lf 94563234840604)) (node (node (lf 1351717) (lf 990879888347234316) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 7674728341350577111096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293449) (lf 837756400565698590))) (node (node (node (lf 1351813) (lf 98964368638004) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 122055320649742) (lf 34637904994319) (lf 34637904994319)) (lf 14967087323) (lf 3408241)) (node (node (lf 5435957261) (lf 963872583160873018) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751533025091626) (lf 6789122477532624715798) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 811051) (lf 981883683739484212)) (node (node (lf 14563942553) (lf 1022435873407041568) (lf 14563942553) (lf 14563942553)) (node (lf 963880284776317062) (lf 972865486348337184) (lf 963880284776317062) (lf 963880284776317062)) (lf 1859795) (lf 819228)) (node (node (lf 127005338443943) (lf 846753699920838668) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107603027) (lf 14899970110) (lf 6107603027) (lf 6107603027)) (lf 3244321) (lf 86869875327006))) (node (node (node (lf 1384583) (lf 119859250413626) (lf 1384583) (lf 1384583)) (node (lf 3288703017) (lf 6789077440436839301140) (lf 3288703017) (lf 3288703017)) (lf 1827037) (lf 3391869)) (node (node (lf 1220755) (lf 116556554731598) (lf 1220755) (lf 1220755)) (node (lf 12685107381) (lf 1044926383081701398) (lf 12685107381) (lf 12685107381)) (lf 9224444023323630321834) (lf 102263507681338)) (node (node (lf 33537319477261) (lf 127558584238160) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077641) (lf 990910676015448096) (lf 15638077641) (lf 15638077641)) (lf 1040503) (lf 116556554731548)) (node (node (lf 12416524455) (lf 990910674673270796) (lf 12416524455) (lf 12416524455)) (node (lf 119311307530389) (lf 122060556402776) (lf 119311307530389) (lf 119311307530389)) (lf 3424565) (lf 918828890305691692))) (node (node (node (lf 1171595) (lf 1015886) (lf 1171595) (lf 1171595)) (node (lf 12148170899) (lf 1044923084412551188) (lf 12148170899) (lf 12148170899)) (lf 1892579) (lf 119855693643804)) (node (node (lf 954862087250813060) (lf 116556689277012) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1597507) (lf 127558248218646) (lf 1597507) (lf 1597507)) (lf 909391) (lf 117656670470230)) (node (node (lf 1318945) (lf 1044913188270882828) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531386380) (lf 120957419634726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056379) (lf 7822203200455068467230)) (node (node (lf 11745468587) (lf 1044917586451677198) (lf 11745468587) (lf 11745468587)) (lf 12618104419557713788950) (lf 3375437) (lf 810743598760230958)))) (node (node (node (node (lf 1335435) (lf 981880384734838830) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 7969741115451901263886) (lf 103915460010125) (lf 103915460010125)) (lf 5973385289) (lf 3375461)) (node (node (lf 6420178585566483398790) (lf 15436071014) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 122055723302932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076870067985174806694) (lf 94566926483500)) (node (node (lf 3825410069) (lf 124804099719182) (lf 3825410069) (lf 3825410069)) (node (lf 954875284410613892) (lf 828750296527601696) (lf 954875284410613892) (lf 954875284410613892)) (lf 111830139851395718072385586) (lf 11677319196)) (node (node (lf 99517413499043) (lf 6936714439023520940044) (lf 99517413499043) (lf 99517413499043)) (node (lf 12322920481182758551622) (lf 122060556173372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3211535) (lf 954849988058923038))) (node (node (node (lf 319495) (lf 963869284625989684) (lf 319495) (lf 319495)) (node (lf 97318524510351) (lf 1044942875219492878) (lf 97318524510351) (lf 97318524510351)) (lf 9224371956933029675210) (lf 3359091)) (node (node (lf 9731956877) (lf 1035930177198932026) (lf 9731956877) (lf 9731956877)) (node (lf 1126003273486450858) (lf 7674566193072293806102) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1941731) (lf 13691297868)) (node (node (lf 12550660235) (lf 127558583844896) (lf 12550660235) (lf 12550660235)) (node (lf 5436416071) (lf 7305793446681575456800) (lf 5436416071) (lf 5436416071)) (lf 2007157) (lf 102259816349724)) (node (node (lf 1035920284480454790) (lf 936825693676224524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295916739) (lf 999913479639531588) (lf 14295916739) (lf 14295916739)) (lf 3309861) (lf 810742496161595436))) (node (node (node (lf 1384593) (lf 13690847308) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 999881590580625428) (lf 11879702697) (lf 11879702697)) (lf 1826977) (lf 3506557)) (node (node (lf 1466515) (lf 117656066375758) (lf 1466515) (lf 1466515)) (node (lf 34638576082975) (lf 828744798969462806) (lf 34638576082975) (lf 34638576082975)) (lf 892973) (lf 963882479369502796)) (node (node (lf 1302559) (lf 15235530972) (lf 1302559) (lf 1302559)) (node (lf 6107553867) (lf 127558114082848) (lf 6107553867) (lf 6107553867)) (lf 8523800663) (lf 119855089664028)) (node (node (lf 15637749925) (lf 5903624714399380570126) (lf 15637749925) (lf 15637749925)) (lf 134705007206597) (lf 3277113) (lf 94566322126892))) (node (node (node (lf 1663115) (lf 14227898452) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 1044925283435839508) (lf 1482805) (lf 1482805)) (lf 13134604257418382426148) (lf 86870478929950)) (node (node (lf 10256777027746147745798) (lf 117656066490454) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 7674584212968361459744) (lf 13356277955) (lf 13356277955)) (lf 8523735119) (lf 119855089664005)) (node (node (lf 10805829785) (lf 7969660049559096819724) (lf 10805829785) (lf 10805829785)) (node (lf 121509793849541) (lf 846773491130138672) (lf 121509793849541) (lf 121509793849541)) (lf 1711436586065690684) (lf 6862999530218191224862)) (node (node (lf 11745452195) (lf 6936696425724523053070) (lf 11745452195) (lf 11745452195)) (lf 119311441649815) (lf 3342673) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p18643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec04e41b1807e06c20d7c03f035d03a601680e886570104195432d80820cb2308c6590c41165e33285968beb199431345c38c66170a2e8c6330ba109c632282708bdf19142fa45cb8bde172a303c61d0c0d16c630e85b0897718f425d46038c7a18ea2ffc64d0c95175e32685d68be7193430145ed8c9a188a2f4c5ed0be517562f686108ba717b42ff45c78c36174a2e2c61b0b8916fe30d85be83eb194c0fa400f8ca2003a2e0c6510bd1166632885c08a3f190c28f45978c7e147a138c5d504e107d62e381f480a3166402845918b2e01422c7c59100a1145e2c78050890f11d424344b585c60ad428e856f056e12e428b84b5184e185633386590c2a10d2159c57305650ad62b982b4857315cc15c457f8ada15fa5f0c56d17c110ce2b88432886315c421844358ae210d223fc47308fd31f60248c7c80f7010c03d4c65808a319261dc043187530560e98c14982f011c60b42a180920a82625c045189531ee27f8c36982715dc6094b4d83a62d32601c0351805301e01a8c068377011c0dd41bf808e06fa0e1c04703850ce60248338866f012419b41c1808e07020d2c037034910fe2ba843e812700cc0494091806602420cac47b03290c2623c830881eb00d407a40f3806a03ca078c03501e1028e02180a2814f010c053449f88ee127a085c04502150436022810c82230114088410f808a043a052c0430149027e021809e8143010c050409580660252084c045021103de01a80f6893b11dc24e449b88ee126a24cc4770931125e23b8496834700dc0d141a9806e06a20d3c037034d0c6e01c831a863300e418c431f80720c7a18ec03906390c8601c8320857f15dc15f4be98ada2fa22c3c56d18f506f602381bc801f161c0074c81886e05321e3c4cf040a080c29e83c5878a0f1c0144c7f89f6121a63ec305067101ee03d80a0842313940cc821098f715c42b7890c953b270454e815316712766556815313b129b653789df073a29b263cca3717620e745d64c77966628041ce8b3498eb005c00c814a98e7128c30f45838ada160a638c54909c215ee2b6857a8b9318f42e44c1986be2f7a2bec56d0af92f960f78be495430ee421845838af630642c145fb8c7a17ea4e2caa1138a054c59e4c6f838e250a312c63d0c4931b627d84848b2719142c98050829f053c028459580a216540cd4c6b8c46193432d45ab8ca216aa2d3c6530b4d31a62db817c8b47174c30d85a298cf034c07e4c65825e0422331c85b0cc62282631c26b10551a362a786418c9a190428f460b8c8a182a2cec6510b39166e329859a8cc70b84403462d85960b1c346460d8c020f4a2cac5bd0b2115e602885950c19053e2c986450bf905360a7801d02990fbe5ef854b095e15e21f3c3e70a4e0fba183c30705fe0f922f1c63d0c59160e33185e30ade160c28b82b298c32fcc32a4c5f849e091a62ec55d09f6160261dc0c301410ca619484848a23144461d4c5b8a5209e41f283150051316654e81551671315e1aa806898ab165402845dd8c8a17722f0c61b0bc10fde1dc83f6983b109460e4c538926129a628c4f50b1918c627a8580897718c425d4657879200a22c4c5890cad31261d2850c985715c41ae84e7185516362b885110b1a30ea304cc490c1130761dd84108c2714a429d83e88b1b184c2c0858d0a1e3072627c6650c2530ee2b88433086212cc61d45858ade1612626c097146d14462b686630cce16342c486550c2a10cc21884af0a2215e2625c0dd02211056151824f05e90f061df83c10051103e20a852f081d31263268668988f078c253448988ea12220dec47708f606f2317c58d0c5e12ea30cc4bb0caa1994317458b8b161862622c4e7188715bc217857917db19542c686130cc62fb2217c35f09fe15bc28785110b022fc42174c418cb218521b3c36706c600a25f8cbf10c2930fe012814a987b18ac3344c3b8a2a160261cc47908f600a261bc55f0b0130d632e85f98c7a17e2619c4df074a0d6c04183769863142c617c6570cb218da616c4a30c6930262768c089857199c2c486150cc6163432a85790a2210ba614c4f5184f15bc2c14c2584020922611cc190cc518ae326862a9843136c60fc56d0af116062b78580983b19542bc4c1b8c26306633286548b9b18f42e64c17837614140df4c15808e06ec2828bfa8b2b18cc2ca42a185fe0ce214bc03703a606340d340db852e14a415040d981b6036429e4c1384e60afa608c34b07613036298853b08192d266068b49067e2d3a593cb1d03a22c9a607cb5b068e2d52606c341068e2d1a605c477092a135a5a6c18d03492cfe59f833f067a2d0259fcb4706862cfa5a2cb4d067a2d12604c57703f6135a603c0d701e130160e882a49807035c09980f0980307dc276836509ad2ffe024834f00d12ff6047809109da089a047c033011d16f632985bc97f7074c023818d037d2fe61d6806897ef0d5c0344bf5827a05040144bf38cca178a5f8c5890ccd08562758214890311cc2a784e509012fbe139829e97db15bc27f835f0b0214542174beb8ade0b8c16481ed056d2fa62a684e905a215ea5f3c6670bcb19642f24215810608525f2c26b056512060cc848097c70d5425444ad8ade184c30a858d0b1219543338579095a16025f0c54109ce15ea5efc571076e10ba251c6650cc5128625080670945) (ReplayFast.packedGroup 6 0x3540794da388ee12822cac1870b29001e2d380069b430f841c5831e852b0a546c44d9f80de028a4a3c9470392250a6cec4d91a85366e06b80f49b0304a46c04d8988f636221ecc47907b20c721c1c3831b330d4418d4d978cce179415a4d9580aa301a6c9c1bf048d36462c98d7e9b1f171c12d4d8d852e091a6c5c141027a30e26c4c1dd034d256e499892d050e248a494c95112b60fd44944d8780ca018c2524d8586be10ca205c34f081515e62bc84229b0712f4262824884fb064c13e4d2d825e34b26c0c0d501e1102e0ec8c52880b1014205853c9aff16dc0bd4d7d83ae06fa6bdc0d5025204326bcc18d0345325e064808e892f069c14b81df0931080e13c8203057d111624f8c97092d00562228014997713b41164015802a09cc29d852919760c541f68d77826a301a32bc4d50406195c21f4d758ac60f1a678c4770ac633c26b9c3eb07160fa2678c3bb19e112be2af83b9095d328665085809ae30ee460d432988ea0ca24ffc16713fd306e60f8c1b0cb135be60f8c890acd33361af84db183e333432a4d6d8b123532647c4f708ea323a2fac5f50ca935ae32e86030a1135a602e81089acf0f0c2064c698b2631a2652cca518f5317632a84a318b9359622586649ac7128c6ab4c8d991a19a26b0c5690bfe18e228fc4bb0a3d357e0ef81a89abb19642c5865f0afd356e127850a9ab3162c3368d5789ea35562ab85809a8713d42ab8d43184d322e33586690c4a17fc23f8569032e322a6a9c531053135266a4866a9aa3112c2064d4f84e62fbc14c813301e5184630886369a37346c3344d4d89b633720cfc22f0456067c0fe80289a970b342bf4d498c06142a6a3c54d058e15ea6a2cc2d0b010f1e2bb83c69a8730b428441038a96307a00ec023003a040c6874d41847206ba69fc287033534f60ff8d3b837234e628282469a6f052466a809e99cf0f3c06980ea873312f4264839287230e6426183908be30e341c084d685f30d1414382f9033616fc2f842438486339a69ac48b06710c4e0a980e885f30f3c17c83129a67010401e8af098cf0d946334d318a4214bc1f44ce789da339a697c0dd18c930c626d8c309a470a9c17a4b3381be01c415d81509663037c29e43fb8322069a073c1d30375021659c8d2316622ccc59b846107f5001e0738007010934b61ff810c9a47348c59c4d2b81ae03ca1fdc3fb16692cce1a28b31068e2cd459c8383068a2cc41a08b3305fe0cec18d4d2980e20242693c0630955166603e814a836306c42cc85ba9a4b0bfc18e4d2386862cd41a28461166d0fee19d833f068e2ccc59b82ff066e0fec59d4d2180de02fc0504be7984e0ace5f382b29a3f076c0d34c319862307a68ec1dd0349315e01c8c569a3717fc2b44d19815e02b458a4d17817602c44fd4b87868e0d0c5c34d15805a00c40178a7a9a270d1c4ab4d1187720ed4479483d8a8a151c41e4d0f878a1042303c54d0c0d34362ff86689a17061c0cd421b84360692684c2d51a0f13a42bf4d05826a03da681cc230afd3406611857c99ff03040524cfd80e2052a67dc077029533e62808c2699ef15042be437986ba0de267ac5571851338e2708ce2847707ac11d4cf38aae338a678c5510a79153e0cc854f08fd33be1728c2887df0edc1f74623858e188a676c2d9197133ae2ac864099d307dc1244ce783ee135a672c3b708610f1e13983c71825182615d853c87ef18241fb4ce3983e33866118c2899bf158c29e4cdd8a82307a64ac54d19290f4620d83d099b7132c25944ad8a9a12b42884cd98252042266bc24f0475335610084b299a70b4c668c54d0af908ee04b85030475333e2cb8654999b313c2194ccb8a82316a664c1d70381331e18d83e6998b0eec1f44cc3862a0f92660c273053532fe11084d6997b04ac084463d8a96316c60d863c87df155c1f74cbb877a11140a3863a997307ec15f4cb784e614f265ac5570a8212ba659c4e10a92307a658c1fb096532be1018205078132ae0cf8226994f0edc1f7466586ca1992259c2d7182512be2568435095e12cc65343ef8a960fbc25684350cce32aa656c4a3086a32ae25985809953007c13e4ca78b0232963338589183d328e1de83e49943308c2bd460781ca0b4c1ea857b0c0e197a64fc4ef09ad327617f8336993715ec63082b499330eec1f24c9783b206ea64ac2d30af5324e2a58c5a8bd30c4c2f480509923150c23e4c8f8652159c2fa8646991b17fc2b34c8b85460a62644c5890c91321e06e8c85825a0422641c1e50951171e2e3859098ff080415f40a780ee029a322c0d901e1138e271864487df31042c483ee81ff03fc2d58516987701dc61d4c6d80ee0282633c445077a10fa62dc4e7183d2ff660d857c97cb306c60f4bdf818a0292550c35d08691996221843e8cb30d7c21a465384ca098c034465181ba0422326c35d0865192e22583c3087d1916188847c8c87030c052463f8836159a31ec35d17bd18ee13d8c5a87df15b41f7463380662ff2194c5610651189e23a8c7e8c4715cc5f24621807a319a30ec47518d9186e2b78aa0856f15cc15b447d88e611f2073c02d01cd121623a8484833700bc0cd431380620c4a044c02b011102160158084810f00ac04340ff807a03fa07ec03d01f9040601e810081f700f407d40eb805a03aa04cc03b0131026e01d809a813b)) (q (ReplayFast.packedGroup 6 0x11dc66f4e878cce16246594bf189b615b42a28c1f199e197432d86250bfe2fc2742ce0d093d388e2a28e229d07098c1fd4e8182e633ea73fc251186139f602e8266999f11cc6678cb29cf709d419a8bf499bf0f0c66f4d4f84ba353a73cce6919e939de082817f1ca539d601181489cb339646ab4e7383b20912723c5571c07136c60f8655094618c20ffc1ff1c052fc62a28e468c37186c5f88c369ce313d461b4de79bce054228dc2c903da137c28d4dc780e2371a2cbc55b0b2d2f9e170850103de2f9a737cde7029118361718d97184d165e2a283b50836165c3064e6d84a2142a735c4d90aae151433586691cd218942ff828188fe0a042b44e6988e6155c2b785450cd619a431285ff1ccf391c3204e65874a2eca281c35f0a05398e265822a87a7196c2f983d297f30f245fc843e89f713fc2c0417d84ba05f4115448989f61222730c65f19a5397e0f782b89cbb0b342be4e5b834e089220ace3b082a142a2ddc4d9097509be01b8035053d09b6137826d001e16ec0cd4e5997e2306272bc655094633d272acbf119c9394e0ba80770145022603680ab01112f965f28c189ca328d45748161167138be6f38e2e9c9f0ce42074e23876a388a675c63f1081024e23a8cea80e701cc0494e1b872a386c1cb451b8a360ae2715c4431c5539366f2853c9c970e842384e038372380a724c11f07a5140e28184ba9c8f159c1e68c909c8b13541144e4389e6142a720c4f30ab2121a71fc625062138f671e846908ca2d4a71ecbd308de2d721eac02d00620f5271dc5590ad137861d28de09c7315642424e37878614f260ac563182918fe2a2863e9c6b18e428543d1876a0f42719c4f71c4d0c461888c909c6301c40a8463f8ab618fa717cb3102a1349e0328d269c5b375422683c89c571134714c3c917e9389e1d285088c23324430885089c4b366c5484d4f83ee38146a7818d044d388e20d83d29c430d4c18c4e1f83fe06e40ca4e1d806e00cc1124e1b875a0c7228dc51b097538662d8815c8427020c27582129657076c0d249b9952a26e40a98b2a9c2f106c4824e1582b22caa1b6c30106d904ce0998d2a989313dc624498582aa055c4c24e1380e6024261fc021187d384618083189c1f01442e983aa9c1b012419a80289c17032c6e84e0998da0912703c061067138161158dbf0489353e1158dbf19d13196022804302e9105e6068c65082d323e2a28c8e8c2b30dc1dc86149a3b09cc6a780d717de347414d4d4f84e6353c0d2806303ba03cc14d4d538a42354a655c1f919550836312860308fe08342854e038a0a356c1234e018402304a6d5c4e10a9211fa5fcc36b00510f261e48369087d094e1d78bf8847b352467a825304aa19ac6d585cd007e00ec11e4dab99ea19ac3128c910cd217fc6a485571bfa159c0938dab0bbe30126ffc1fb044d37f668d8cf49a9313d426c8d4919e90cde1a783369acb0f0c6b24d1f89da32ec68f822a9ac3007c011814a9a8f3584285499f81060b3c4cf466180e2024a2e5c2d103d609445f482110b961982311cd4718c2188a074c11d01d10be60e782f88c7714ec31d4657840a195a6d6c05d1a55336608b8dac80b7155c5e7401d80b6007206ac0d519b136d605a8db4862704741894ce78236339a6fdc1cf1a7d0436097810c80eb077403a4db383be36ca685c1c71a15324626c8c909b4f12fc6d34d35869e34d2194c4fd0651086e0ed821a9a3302c468c4d17817a345a313c55d0c4d188608a86208c3b157430e424180de09026cfc1311a5501e606180789a4b0d246924c7d817e367a1ecc35307b130561a58c7c831b063460a42a186920a825a6c0371699379613b8de49bf3078c255410d880204326fbc347017a145a04ac0cb012937d62b1849c9be705cc6364df186aa0c826f7c0c91ba10e1e06583871a5137b625e84cb044d37ae00d831a9bd317442dc4bf783c62fda6f3c07f00fa135a6f2c2750051039e0c680e69bc70514014437589ce0d741ba4cb78aee32da6f0c35b06e9377e23c84770a6e14b42068ddd86960ce2125c3e707ca154460342458496132c1224ddb83ee09746c1822a949b29341fa8a449b9f373c1c74dd988f20c726ebc0c118d9375601080250291374e0638dd180e2023a647c5610836323a5e7c54119412f2e5268bcf073a2f2a6e7c4ed011e0e421ffc02507fd2cc60708b309b9b01b4055808698d300c41a18c548bc3010463445a9818a0282117c5a90bc236b2112c225098a08ba1ffc3ff066d372e02e82aa9b9305ac690417d9a4233a2003c17d000e16d26e3c0c70121371606080a09b870bfc1a483188b5f17842d7410f82d2043a6e0c0dd021936fe03780bf01211a2e0ef8bfe8d131a2c34480689b7b01c43194dbb802600640344db98022005c03440d981b203ca003c59b000d0a36180831a80eb0a340d3407380e601d426b40e9805a05f42da85b70b4e164c00180e89af30d5418e41d383a635e2120c0bf011d08fe11f824109ad36de0b8810e9b6b083c0444c5380c601946294db386aa12aa6d8c5911b5f17841524dad839e0a926c8c0b91b2101e603c823f014532761a48c9c97ef03345fb4dab80620d1462a492b87ea24aa6d3c4cf045a369c1154c6f822a034c07d494198de2502004c009033536a605f806f013d369e23d8d1e9b4b019c0d341298252) (q (ReplayFast.packedGroup 6 0x18d626d8c428c4f113c0c08e528c3f0ee465a461989ce15046b58c5a8bfb05340a483bd003e2fe22f3c4630bbf2f4c527839d1799174627f8d54882f0b4c2be43ff806e1a2a1a6c34d07fe34b2146c531082d08362208ec1084a0a3410683e6851b10946b28d81180e3acc207805d182108362128d6507860a340328349180e08341f4428f851e33c22ddc0c10b07372c17a456b9386056454f45518a020aca15cc2b90b161932271c655189e2a82253c55f184d11f60018575099a0dac726442188e616ea20fc47309c2186463843cd88ee129a159c583079a144c15943cd984e143c2c142b9859613a40f685e70cbe15ec28982b886c3172432e857e861f000c07381bb03ae0a62186c1df03490ade5178b2902c22b8a157c4e71929082e2ba8e36831306242bd41f380ee05d20d8c00304e609bc6ba419b893e062e64484988313318415c41878c8e3a620a7c1870362342a001c551000607cc442400f89f239b2001c1f311423a2465984e30cba180c74484e1029e142c28480bd0c4a36ac0e680030a2a107c29f847d061e00bc32d85ff0c7e195462785f30ada07cc239827f001e062c2c885bf031218bc1af819b03e622520cdc1f31aca223a0c4c1cd041606240cd418b8df635941b0414f8006145432d85ff0be61974301862503e63a2429f800f0da213842858509017a36ac0e6847d061e00bc15a8e0e801f1084724856a8007107c74484e10a7e1974312847d061a0c3c6d5802f0cb617fc3018655056a15b40f9847304fe159c2b48421079a0abc667818b09c630c428480bd0006053c2b384210c7e15b42e8800f1aca1bea001c4e10a120abc0018c690bbe0ada2e8c5670842313c2b6800f06c33064381400f8a1202f40178df70b22003c2df83610336082c317414f87561bc40a744e383e613dc43c441f9d120ad420f418f831e081a25ac4e11d5611f21c7c4d5071d12c622785270a4210a40828410891305ac6eb441f83e621b21eac4f91cfd0ede170877a856f0abc15242b5862231ac64942af839e36aa0f9cd571d123a1c61182b5055e07cc0af8e890aa214fc2938521056e13fc75e81810e021bfc6ab84d91d92346c3358419083e108420d86250c0623ec648847f0a16113c20883cf039e3644082810701e629d215bc2b5055e07cc2938ebd11c50ad629f8e89055e0dbc72c83b70aae0ad430f86010c6a191c1ea8567083e108426c84f50a12142c23f81cd017a0eac2fe86ed0b250ad66278cac85630d7430a42af9d9e3a242a88d5709b213d433586030a1208f46ab866b0c4a3a24767831110d508f674888c883e7355c7688e55047a07cc7688e890a7e0ac46ab8cd5055d0ac645d8d571d9219ac20d8625116e138c6b288a2855f08f47688e89055e0b5c335823d1d12154429f85010c06189426c8d1b0a16094423f82a3049e1f3c0cb80db044a07ec6d642af8cd217fc3358625103a0c4431f880d1aca206211ece891d0e08f2136c2e50e1508f62ab81f30b0213fc280885119aa1ff2106c5270a4235420f9c1f30f2207cc1068e8909c2016c27f878683e708342ab8e8905c607cc6708c7083e70b8c67a823d05c61cec1068ed10cd6199c31285e30bca0adc25a8beb056a12c40f98e8904fe14fc188847d08fe00c418682af0912189c0e3826c855f201c44987cf10d60c5c44e423d841a155c28081ef05c2309c33385e5056d08367448ed1041a1084764420d9d120abc6718d49055e3b4429f827f1d12338c2ab8d5709b213d473c8dfd1b3a19ac15881d1180a02f4106823d0bbe174412d4ce385c61e42157ced11d12338c1578e6899c714fc2ab8ce31d1139a67348d569da3308c767ce891d0e355a766c4ed071d36b66d68dbc9d93155c7648d569d972edc0b28a4e9d9319a42ff8e9898471544441458598461612763c55f194d033606683b09d13154443f88991d12226a762c7cd186621d2644c34f03be12aa081c4db02051226020803f0911307e6448c928beb136c72085f5183d3436686863e9a37155c68d8d569cf713dc27c88129cd739ac6ab48c180ee052245fc8bf09b6150473d88c09d8719a46ab4ec1877a110421f4ebf877a3af622686649d77308c6494eb9803e008c0a84595838e165275bc06d01313ad629e8b3108720542759c44108e23ac60988c069d5f0ee432c4ead9b563aae6358cb29cbb152c72e4e1582a6385200ac01b0029007602a801c89131574244454f89ca153a03ac19100e9322e2a18c8a9d4b0a9c7524ea980be12aa753ce53018605d24ecc9d916b912de25b82b89d4b077c06d4ea380ca01741d84ea198321d52624c4dd18913a7e17f831a99bf13d428447d789ba1f5a600c45119bd0c5e2ba84770a0a3002077c55107ca0fa418b80ee9d3b13747134e9b80e200a259ccc911d320c2c20c83e493832ce40ab89c09d33150c2b34e978a8608321a9c35307d903be07780689d2b158c1504e938776109420784110a42158c15083ea9d230e9446b4d979b2e33d228cc51908693a3e16287f69b97017c6e54df78a1614246fb85669c97159c28484191c9508ee128823a9d1b158c2084e8b8c7e22e2716c563078638b419a846308193a262a28e469cf7307c6b1cd630ca9337e1e185750ac6337c73d840c882b13cc20a4e7780ba39da109c2cf03d609441094e678bfe15142398e6699bf) (ReplayFast.packedGroup 6 0x4410886ab0d2e1ad42a681ea842300442a5868f0d4a07ae2be865d0b9207ac12886b104221b221edc033006e07ec16c8cba87b300e41ec83db07ba0b9436186bf0cfa050c31e86c687bb0f7435f8e5719250f7601c86c287b7004435380390d560ad435643d980221a941e6c6bd09b60acc16686708627039471142b385c20aca15cc2d9044900e601a803300720c4c1f3830d006a00e418983e708320ae476486e486270c4c1e682b909b613d4223858d0dc50c4e15c8313088e0f6c1ec86e486270ae401a803907ce106476483128573358c66542b383de1542149c2cb056506f601a803700060b5c5f7418789ea142a009cbe918d61202008c0111ac61b3a008c6cb002213a466e401180221b0c0c380130d1d061e0c382c1037a1a3a0c3c6cb0a8200cc01b81870d2207dc12e82290afa13b432e86d31c7e1b5a0c3c6cf0d9615042ab856f0d1e06f416d857d0d62197432d826b0d921894733417989b63282008c6cb07ba000c0088209030e00cc01b847b05ba05e439586d705261aca0bcc17908820f740018011030e12d415c86b6896b05e4220847b002208241ee800305ba061c019803705721bf4149867682f300440c384eb07ba14fc001847b098e195425181790969131e5f4857b05961aca25ac6cf041215bc36084ff06b631ec36a86f703da18b420f447b8d9e0f7429f8529030e0044275855718fe0b042bd8655094613ec36044798492305c12243dd8d96061c1ee83cd0d8d0f7636783dd188a187c37443dd806a00e41dd842507d50f3601a8039077a11041f640118d9e155c1ee80110d361a7422083cd0d2605e463d8698802300cc01b81f70026097411484c300221b1c239c3bd0882113421f43dd8d9e061c6ab8c2b0d950c7e27a82b0830f061c189c31f0dc9061e01a803300720c4c367855707b2106421281870dbe1b3c2518c7b0db50f6601a803907ce110437186e709c2310c36d43d7807a03fa0ccc1991d590f3674383bd0d3e19ac33486250bfe150c01a80390a9e159c20c83eb00061aea1c1c2d100b50c7e01a803300720c4e22383e7061b11ac1c8429588e61a32149c199133d09361dc8d5c80270b640de4011802600440a4422f82462a3a10dcc1f0c7d06f612e8e1c82f300d401c842507cd04de023804309aa132412641319a6600fc56a840b15ed04ae095817a825b0d2474f410b846a096a075cc1719d206ea06ccd0500060362074c3d707ba14f2060ccb30e81021e5df839d177501be23b84791bb9001e4a7800707b204c2026c33f18a9001e6d180eb010e013c02681c501d201bc23d8927018236240d2827f052608244a681550216001c48b410b81d2021c060847b043623244a340eb810e03a414a80c191922502043c08712b902860618df2810f253c23b82a100de253c098838312ae02ec092891508f2254c02080eb122e00ac09b858f0b26166c2db817902be03046ec831f00c20dbc0438dcd00d6028449040c180de04944a78131070603ac48b813712ae02ec48a8953008200ac2c985b702f2057c2c785a701d20f2c1f08579124e0fc40608313025a034408540eb92a60104037894f02620e0c4ab80bb024a245423c8da10716249c18f802d079608ba074c94f02620e0c48a806f08f203ac0de80e912ba255c48b80bb1b420e2c493831f063600b41e5834912a60104117c579165203020dec1c508ee11ec4a581cb037e250a074c06f016603ac4a781310706245409b81bd07960f840748926837b01bc059802b129e34942f08952826f01bc4a78153124e0f846ec80651a5504c66d18960825737a412d40eb824a048c4a440c192ba24ac4a9406f80de258423480ea80df253c25a806f06aa228c48e84c7099e247c12481bd123608cc403812b100901be4a78355114611e418d80eb098e133426784bf00860304117813107b204dc1ca8c5702d601bc0ec8247013d04c64a780eb045e04c423c8d790a6e149423483e8826303040218355114611e418d8d79099a133c25f813107c2315c1ca824103be0bb4113422f88de03ae4a7893f06aa228c40e8beb129e12d448c8703127e0d541e68933126a248c08f84791af20f2c1aa831b008600e426684bf08f607640ef892f125a256c186893707b20e54037802901a208bc075430d807e24c405e8923005a10641a3877b061a1652381c479127e35e41f0893a861b11ec104830d0e0524a616c8c7e8c23136430848dd996622aa25acb6b127a257c4a7847707060a8425a8955073a254225ac94f07b211dc15085370a5a10340878929129e0f6429b852d08ee0a8420688dd11be04ae2a484b4821f04ac087493d96d624f2594c04501ba2ca25f5c38312752dae22f8b6a8ef714dc23c852506aa1dec6bc4b6b88ae24ea594c47b08f200cc74d494f9b46253a571c043008e0932517c50b185e15f2461ca2f05a60b144614a2f8ece0b1c3a249159a2625721c1c4790705232623b847b1af922ee09d813f187122de450882d058e21723eac8b70fde1c7416687d4916f22dc46182d50e8922de16582c90ecd228e0f183cc903b11dc0f28be28ef735cc18d4703922a24c4107892c8e030c2c1f546ff89e613dc475428b84d60b1c14541bd83b206f2252c06100be1292376c285050e2daa368c2d300b50f1e426876701ca23da137c00304de0f1a345c44f081d)))) (q (q (ReplayFast.packedGroup 6 0x37040ba46ff89ea1bfa4e3c4c31c8926ee01483c1061126a604c8235046e2dd24d0c04100762892097c12f1b8125f64be8a6e87b329941ec8b10933f2a1c5bd828716c51f5e26d84df0fad264626d8d6b19a125f6590828715fd25ee020803f007628724afc02d006200ac4be40ad815a257a4bcc4c7178e0cf45e0496983a2073453c49439286294c08c8a66925f24bc5284951838a07040ea494f929e2df44a7895092cb00fc01e8ab2815b02e4056495f815a02f405a8992805f00b4017802b12f525760b18a9e92b70974753493f927e2c6a4abc1dd055525565068ac702ce2cf2263c33f098d0e3e262838e924f02e44934935926a249a49ec11d127924fe49f8adc92a707340e88afa926b02f449a45a980ee16a24a7c1cd03a2253c5b4494d929a2e424a8c94b129f0a5c0ea494d86862e224a5c1cf16c9252654981cf14fd251e516816313dd05c60b88412845f1dfc1174943823e047408a8ab68def010c37b40db83420a9c06d431d87da0c746f580689283076c0f080da815b02b405980bb135502b64c880b7162902ae05689fb01562642058c0b70162259249fc161145524f6091811714ad24ee02180bf00d1249e68c8d17144d247e493891f13b918de26d850d0c6e162467b40ad816602b44b4493789b61504517477b80ee1dec12281d9182d24ae08e892a926b02bc502493383262fec14f4931815e02d44b2492f82c22bda496c16114bd24ae09081151581049608b812514b5249e0b0816514b1248e0b189f6924305840b28aec923f058c4f345db846608dc4f04111880e044225fc4bf099a0e4a2ecc03f007627e20eac1d50bb207245b945d996fa07560e581d116e105c60b8840c81f707540dd4009839e33642ec85db0b5616f400480fa8b5f045463785af05490a3613d828c923b1e1417287fa9237141c26b491981060de248bc315005124562a08e028e7f174439f4139820a04e2464c2db1a9d22ee2a08e4691470d9c604429383da0a4a20fc35f09ee107a40ec5290a760f923bfc121024a049c533477b80ee01f41244741871634a2394c0631cf91c1e27a861a8327064c0df470384d620b237ec06501e20c720bfc55d0abe222a09cc17f02711bde06180688dd307cc0a846e7808e076403446e5966214f465481508dc705640ab8a748dbf09ec0a540ff93762a5c0a98b2c81a700f406980fe8db7018403382668db3131425e8ae28daf1fc4172877c8dab00c4017802b13411b4e367885d05ca1e0a367c2e105be1e4a2f6cb1f15fa0a1c53445699b7236ec0a8447d8fe60b943bf43f386d211f2049c55b0c5617fc049848507e6159a23fc5430bda17fc23f8569032e0a8c14c435383be079414e431d86a60fa2181c30306391a4e0f081dd044914563a082cb0ec5143e28785150d2509be16b826e8d97058c08046c983b60a621b0c1271b61085627382d506c20852363c36306111b0e0158031138d1b06015802f006200b453e897b071629ea35fc07102911af675184708d770ca461e8c7a82e7035c0b981488d6f07040e18067004e0ce2008c011117511f6008847c8bfb00442fe46b5802238a2077c01101dd1ace0088e848d63004460046af80222fd2356c01117f11aae0088e2a8d4f004470642538022094a352c0111bc91a8e0088de28caf004432b46a180222fda34fc0111b15067e008819e8d3b0044657469b8022343a1e2c0110789194e00886528c77004431d436780220d9a1e0c01107811a660088bfe805300440144069802201a234bc5770aea0532349cbfd086116162c2857c8b77030c2dd469189ca3a5a026c041009909be139826e883f15b420f420d88960832146c53b051918b62a58be487a31524316439f874a0e7a145c54d0515071e2a283d0829f071c0a745f58a8217d2347c4f51cf51a360558eb68cfb000c6604679800632da14cc00305310a7e001829e8537000c14d45538006154a098c03d026105ae0b58cfe8ae7000c645417d83ee05f228dc5730a3519de0fb8e048ce3000c68e463d889638b2316c56d199d15c61728c4c8a0715c428145e98aae37f22f0c4dd1bc1013605d804c8b970b5416887288b8f355c6398c90821707242e3810a8b2b2bc41ce8af28b1b05940b189f48aa3293c57a8167176d142e06e8d6901490a76001829c81d303a44e78341139103a619f83471395036609a80e901b113ae26c84db113113861b88db4899f2eac51a839d175d131e1a18bbc896b00b401589788903180c713439f86b613dc1cf447b8b5e04021eac237046a2dda116ca29144208cc51a403984ba33a4122818d1bd90096010802502a100d627681fd011608a2019c03106e20d0c2f440118d961b242a480110d4a00cc1ea868e806700cc01a4037897a132c116403580221a9401c8037006a036c16d868f0d961b2420bc54907a90f762a08c3087b725a40a989e2806700cc01b82e905de089215cc4d5072500e61ed86b10caa2fcc01c87070a9a004435784f918620ae436c826b058e397a1edc0390e0e1ac42a684170cf10ae601c80110d5e093c12886a1006600dc15c43d9850e2be2043c08714790f3654289a902a62c4a01cc0390d9508460018bee83d710ec0a841bd858e0aca01cc0110d4a0f341ec83db002206f434781eb0d460b4401c41eb87b20f6c0de868f0d62172c36440398072) (ReplayFast.packedGroup 6 0x1ad443581b918be31220bcc17903120da442e88850ab6397420d865b0bfe3a6444d4369961a214463d86670b12040e08188528313062442e8189059a136c1b48879049a22521b4c003089a11041de8c6710da156c5f0865d0cb618942ff8b39113506260c4885118f6199c62085891d5e215c2268c671996213a0c4c2cd09b613d4159861b03122bc463d418990e606042268ec10882319c63284c306d60da435a87fd10be232435287c90c8a387a0bcc18902f20f4c41988b305a618da1e9c18902f20b3426d882d07a622120bcc54102f21c0c57d84db19491c0e2a087031a0231ea381c82f0c6e229a0bcc2cd0abe150438184ff02f11c0e43788250c6f136c1e9c3b501ca106c1e94189904221744108181059a0624553889483130b342268ec10882319c63284d50d6a21b443c870309ce0e942a084f7031218dc0f7824f1a762022410c82116052c361668b0389b62c0627a805a9163152c2a488b095f70b4c166882e954f136c67b824d0caa21e42518e7090430b34410469d8772150460d465987722a9c32c451d84a224da25cc4b30d3a19e2218c57b0caa313c2198431097214740c44aa78b1639824e9c65d19ed272e1df8cc2826f0dac1b48137005126664e58b4a8c8b07b40cb821487ef15dc32241b7836e34e207cc0f907ed254e4e98aa702a62d4a07fc0ff0dc626640aa89828bb7176c0a9895295ef08dc11c8b6e836706cc1224af189b6340a380c575098613241b28e128a6f04944958a70800f149429b8701000d2bb61a78c530dcd12fe003830b097d2ba65928a73050e2c02571c1dd03452b360fb8d8c958b0d447084aad87ce0d446634aa586aa1b9a501c2330392363a4f6c0410076280a496c92d13d92a8e1e08cc300512a6e51b8aeb02c22cea4fdc25d18fe0bd403a82248bfb035c2fe45738cd217fc33586250ae614ec59c45438a8613d46ab8d1b0cd60a8c3018d5b05e926b64d689fb1ca12a6639482f48d270bd434982aa942b2854566816116051c9e29783e485871d0c39382c30e352a5e171872a95272d740aa8aac95173664651426d8e3e09b439e4a898abe1cca543c9c117352a1626d84df0e3526be3b385cb0e3922b616288ac9187230c41982cd109920864d788209507032c6944a8180c23aa2523c17f0b0128d64a6859294170d441a5830890170b8c42d47bd85aa1ef23cac2cb0e251c9616582d10e490ede1db880b0f2928262a08cf290170b9440543b785c60eda390c7211d1e202a4f3c1f9005126962a48ca09317282c0b38ac489a313441cc8e2e8def1bdc545497393162b0a4b6c9731411259e4d28a8302a62c324a9c953046608dc4b3495392a625b22edc5db150208d44f3433d947e0cf452349f389d207b40c449ad935a058c0b08a34935b2ba40b289f292bb257452f40b583a22e62059c0b3163202d44cb40b3817202cc4d64a7f94c608cc534483b98c62f9c403442f8a8e151441d423f885e2fb42be407b80f608fa53ec4db18a129ee5ae8af502c2293a268c4c109a20e4a519cb7514662e945d4833d016d02262d985b50b3a166c04449f981ba33f24c9c99313f22c52346c2370d1928762b184a08b0b13d42c24275999209d24a5c13b143908be08e822e8e071c0c42e41eb80fe07aa365c1170d95003e26f800e82e701dc0b9450b83a2252a06dc2db01b5049608e8124816302ec058410b82de142a05bc03f021500ce05b80328c3313cc30c46b38ac61aca358c0030d6129e61718d968ff30b9417187f894cf3b2c5ae4a5d8c120532491c9551242248a52dcdcb1ba129660ba8c6501ba00a252bcb11023e2992528c0b901762e3a1e9c57f0a960f4a04ec237015e02742d1c5a304b5124e24986b687fb0ff420081748c1315dc30449ef846e02624d1c5770576004429e4089811209443464953846a268a047c52d0a5627bc04743ed809200a41e082ff07d9073e4a98af9039e2c4251ecab5162229941ec85ae83b312ac250805f03b234e405149cb93962a8a517c593009a28b601d8a46830f30a46168186945312f42628246944f136c02d427581ce070c13a8298944b035c6bb827302a128866f7898085072a54548828314f926e608e8a908a1b351428645fd937217f24d3c4db09ba1d2a4cec153133924c60a989a68c0f136c30340ab926202aa50ec13f140b09e401449bf937e2cd24f7c4ed0432135a498c0b9126124d627681f90451249e4938934933f2a1c4cf85af16f50f561d28752845b0f5411689ef170127c60b1816513e1191633c864493a32d44552815313a127ee5618167141126fe4df8153153527e61078afe93ef0f2461f42b98492360c15c49eb803e39d20c9cbfb03260a724ddcb5f155e054c4ed498593762c624a1c985128524be497895492e725cc4f549bb935a054c544491786ce245c4dd49ef84722db24f1c6a5053527761018028939f04d469549bd84ea0a724d5c9ab02a62a1a4d4c06d135126164c289bd02a62a624d7c2c505a6216a37bc153135d078e0f186f69317262c0a98a5c87ab0f5411649cd8b26173c12d8233046e27e24e5c153139926e600b814882af2d7c4ed81571741266e25e8e62930326044cd8a72930326e40ab81551301266e70a899692872cbc53b8159133524f649e8942842f085c65f4645826a19121cac4ed072925ce0a989729393)) (q (ReplayFast.packedGroup 6 0x10c603a8dfe80df009419c834b0542134403784be8843122c283441d95262e7a164c981153a25b417582c8883719840978d28882f2c8c547815313650fde1a3857881ef00fc01d8a1a81eb0e64224401d81ee03d4682801c87db2bec41b43d3877a0fa21e8c5a301310ee65548b5702a6275a1dac2cd0f790e6e2a0836389b610c21acc50f09590cc665987cc864f1c8416982cd0fe506be19281af10610c9616782c505a61f4a188c3630b960b4c3e242c9846e2612157c08301ca106c4bf429595222c940a989b48503158444f41b989c60aba00dc0930302006c0a181b9096633540f4828105920c4416a829509b6310c34e87e8852b0b5414a861f0fc10b2625981e919aa0b24188c5870d1e0c441af83250fce241440c84df1aae19ac333850318821462192c35f077210d430b858b084219b4738891086230c9446f42c999aa161c34784db19ee195462782c906be146431742c999ee19542518cd5059239c41ac42c98fc2204c20b88e885030b5c1648311064e0b543f682810fc90b2666a82d705920c9e3f5890d09be150c48342c98d1e2c0c3f6851d103d06e6049814300360c9c0dc824d06620d7c27b83630c2a0b221b1c84d059e1fba198c837059e1f7a126c2d505a6136c3e28c430f7d06e6049801b02860c9c0dc824d120a20fc3f38d570cd618942a788fe849b093411f8cf70cba189442087e90a9e2402126ccf70caa128c6ab88e08373050c2c3824d11420ee42af8e710cd619a4333862518823abc41b81b911cd09361dc84db19ee093432e865b0caa18942518e711072156c0dc88e8864f0c9c19487eb059e211a194c2d505a61f02193c8951606224a192c70711d90c4647182d50fb90b2641f82cf0fcd0a5646f82d50fb509a6282824883ff1f5c58041c99b02301c02e8e52803706040fd8cb105b233b4097801b13f6097417a803780ea36f200dc18119620b640978ced0a5204fc101813b028600dc22b845b08ba0a5400d82c90c25006e0a18cb103fe33b4134813f0276050c2c38cb10036252c0e4868f0622186c38443118a82136c2578d710de5072637a86b901ca072200dccb105b204bc676853904d2080c00d83631146373c278830b0b0e0c4430d883d0ab60cc41e381c911ed0c46188890d1092344430388f286230ca447888471cd6241a164cd9515450a5629d85310a5204fc101813b012226046cd8c07103a1bf40318c9d037612ac24e82c9062104be1328582806f33b429d852905b2080c0a18cb103f6060419280371a3e31f40ba8d7b025e35cc0ffc88f110e0d6441f88ef1cd623fa01bcced18ca252c29882d90406050c65881ff006e0a54188c3270736241447088d10622240a1cdc88d06b3136c6218870864f23ec46d88f906222332192cced04d2050c65883250d1e0c9c30d883d0ab62284198c3b909b60f446b888e8864f22542af83268653136c02d854305a6210a193c89310fa2fc4448432599da0604632894b0a7614e42988529027e0b64101813b064a111c661891707ee0fb2192cced18ca252c29882d90406050c65881ff006e0a54164c68f05920ee4192835d1542185430b858b0bc6197c193832910f10c9e4258cd312250c9643588230cb2217a164c68f10ca13741648893062221ca164c90b108a1b44484429585b211141988497044a098c6fc81bb093100de4cd8e83006d07fe6df8d2900ba27220f8c58b0cda17420e4c41b0b2e24946828958835f0b1416487c282f30bac2328980826f15042b34093826e024c0bc890511721be437d88e112061bfc16684750ada136c2a085590afa24dc32e865b0bc6180c2ff8e41090a142471d856703920c941d4839b024e164425d85c503de07c40d7417981262234049813702f222fc2a08c5d184105e644582cd18ba33da049c13702f2024c48988ed09fa07fc48683290c5618e414a8c8f11ed0a562268c671d3a2352049c179026e024c45788bf03fe22f422685410652323c31488b30b12319c62d88a483ff3abc14a861681270b3404981ff064e136c126890a83ff07fc1668093064f0a544e94311874a186214ac5e3065107fe16684db0dfe156c2a0857b0cba196c2ff829511ea06040ff42958ab6106c74c890e83ff180c14a409389b61bfc2b688eb0de21bbc2b08541126e15ec32e865b0bc6180c2ff80931c8212142848e3b0ace09ac0e58327017a10746d84179826e05e443b86bb113905e609b86ff03fe22fc35d817883ff136c166805a82f330dc333858911b904de0bc813703fe241445c88fd09b60b342a0843083ff223426d81ff116a310c45441ff859a21c411f8886826f223c446885509b60b3415984f5026e21ec72e865d10021b1431286030622218c0ff86aa86230c44444413789b60b3415984f5089a11cc633813d06b213544318be10cba19545f9851b10021f2c09b825d1a750dae26d8a0886d306246144295889a1104725428198f606266b6866682f305e40c488a10abe21dc63d866b0cd2199c2ff8c411d5e224c140863f11050a06312800308820ef459c8898831305e4450817910b6157c2b7818902f221dc4158c63110610bc63d82c5076a19a433386410bca12da0c4c1791142062442d41b98bfe151c26c8281052906262af88770d9a20ac63d82c50cd6199c41d8603188214147578893089a3b042208c6709aa) (q (ReplayFast.packedGroup 6 0x25342578593007a2952028c22f005e00046c880b9137e0b9c080823315a5000601f803d00022b244c38ad309c22b42019c01b020a05bc067806d006601445528b6081130bfc1a48c0b067101460ca824314b20c0426b8389036500ce0e7822f005e02b400d803300a211241dd83eb0a4205c42058b60810b283411b89c480a305bc1f8836f088e02240c280f50176073c11780ad13da00c44c98085164100ce05d816f07e206542ec8a5900a20bdc2ea808908920f2c2118b43132a00cc5a74089888e03f2036c16f019e006c082822f005e02b41f8815f02f616cc2db859d00da022422483cb07be10141b681b3154a253c11780ad039a079c07489bf17221a3452541b38486327a044c16f019e04141c4837f09ae090c55280890a1625240c68930811305bc0678105154a08bc056815f02f616dc017808907b600ec2c981e7135502260b780cf020a2a94056815f005e319404481c3067601a40d981b50a0d079e1a38bda838712540f3408986de08bc0af817b005e319452c83c505fe05c42b181c3046204ac0f380e9041e022450b41e7845e05ec2dc85b7145e079a121cc65048a065452c83c505fe11d40b8406d845e02b40af817b0b6e05bc00d802f07e201b422483cb07760fac290817109de06ec205894f039a253420583f103d5073630581cd0b2507ae0bd85b70c1607ac110c0b917820d145e841eb9b220736211803b092d06ee122819514b21a9c182891a80db057c0b7810518ca111c15c80fd032a01b437b818d839a25a40e8899c80db08bc056817b0b6e033c017806d031a25342c9803b07b5063657686e7067626842c9406d845e05ec2da859b0b661674017818d037626fc0f3833b00d206d435b833d01d201b44f741e7845e364401d8a4a837705ec2da859b0172364401d8001147e285c2708976831b2bb4373833b1b22010401d80011476290450984e112dd03f60b78c6514b20f1407e408f84660b9a043c3cf0845001600d808f020e38c40024031810e00b40188a6a810f130470783f714da0f3c043418b8c16164c211803f0076287a07ec6c701eb154c20240bb81762d3c1a28b4081770d1c1a18b4281730d1c2714085969e2d1c5a08aff05f229ba003c1f718f900160478d81003604140838045064a0824231846908e60fc40af80b905d20bac056816f02a207ac067822f000a088403780e7000e0ffc0ea808508920f2c096895f01ea127c05d824281eb257c4a681ba8177127c2ec80fc810b062c150839280df33a40c68244800f039c07a850700de11241dd8007081a14ac6f3406f897e379c291852b0a6601ba002c22f00fa01ac0678eb9015a082400d83f102be00bc05d8035045211246c183cb03ce158c0b88333025a15a40e28417000a124c0428243093e26aa121c5d9169e2d041a28434810b02145c381bb886a00fc01d8a18810b02b424f85d9037610d41d18084837717641fb8b0a800b00bc0568005137e2d540bd85b30b6e16745258099007608dc51a4005815a001437b8b1c800b2714002817b025616dc11b860b0486125a002c02f181e03f401d80050376125a20bc22f082e12f401d857907ee0d145cb44bd92d627940a989fc83cf00bc11780cf015a006c1f8815f038612844a781e700d20cec21a803f0076176450c849f8bb604aa117c22f0efe13f221ac0ad0b2615e42db817b16b1062e2b18447031634941cc40f58ac637d4206849f1b660eec07a43a3807e08cc50187fd07461fea1dac19d00d1090e1a384228377108c3078b0514ee16fc69f40fd87ee2d6a00fc1c30382007c02f80a281770eec2248035126a0f1205cc08f00360414022832508c611a46d3816f004a3ae46ed869304c6194c0dd80b90ac60ccc0b8849f1bea149c1dd84bd1af2134422440b9811e11a46c08504811f0c94104846308d211cc00d83f102be103c02483b50a06143c2a382e9043e05d40f980bf1b7e12740a880250e820e04295852d011e034406b8d151a6a24f463e8339129e08c4121833b01fa02ec21a80b9133e2b6221ac97d086902ee05e80bb147903f607e803f007a25940958ace81fb145c6c785930b5616dc07e817b1569143e064850e8a07103c02485630a05151e23482f5076a006c239846908c6103c024832505de372c0f98d29093a009475c838d0ac6151c0fb83391b4a089a2a3c01b08e611a42318546876b006c239846908c6103c0248325076a0bac0f9849d004a3ae42b1854703ee1464150833908920e640338d928a8f07cc2078049093a158c0128e070c4d007660e801c876b11cc2348325025e0ed4287c25d1ca50ed6097899b044a2b3472943258036143c0838e3108d20b742878d8108e603fa0d7c1af064a0ed229cc6db0a3b311c4a1451b8ac60ce2011c02700460ce403280f08a3330742b18e9306720194603450f88c611cc00d840f00920b74234817503e6090424e81510ac6035c282c4a112850ae61cc82b882ab05545d1450380e2127227ecb23023e048c538449792e2125c50344e386862f0a260c4c1008200ec52144c19796383a25dc341068a2ee225bc0e7031a3092257c6211312054c55a4155956205545b0449d9d721a6c083815080df1b9420684c100dd125e0a989e8892b125415044758ac6141a239c44f003510c62188cec886b29bc55f8b410c422d3c2d685a719cd) (ReplayFast.packedGroup 6 0x253c110803502f600ee0118b3c806b16d42db85bd0b2600fc01d80f7141e37ec4f040238bb2273458e401d8a42149c208400183020002008caaf17b20f3c5e2400583ee01bc1144001800a301c00d8d9b1aee3604000844f0962103c1838518800b0044002800100362604541837d1c16113c2358ddf003a0134541401d98ca01c4101813b01fa33b4604802902de303419a80390a0d004600280010036113c2358c650022360400e8d9b01ae07cc20785210ac60c1c01180288023006c2278c65000a11ac05f82e905d600044c2829503a200d4662801104120b6475c8025011e02cc06480c502de304420740c9953a057c52c896d00d608dc1e8408f804a113c1d6808f093a05442b181071c9d023e276807f1c35004600d8001000a11ac01a80bf05d60ba414a8139089e319416e8577057a0aec09f80110192103c0b789bb06ae0404164808f1346158c25283b0811f00044b6800506ae0ab454e89850036113c632815f07660f140c2808f12ce1b9c01e8c25100e200c3f881b90ff5023e0e88d41011e170c2f5410186ae04fc15d82bd075e094c37381df032a0f1450e89a28193006c227834b080a05d40ec89ba806b006c00280bf00020bac174846b0272113c63285210a4e104408380c905b200940a88553155a00d412981df1375032616e82bd0036001405f852708d614840b885250a4600042a983e7025a0bfc1bd838509ae34d44dd40bf9506382c16c804d9c620094083844f08d60eb42078503067100ce1a3833f17910016002801b089e000423884251a0a2762002c01b000200142278471084e10a46f7800798ca194a002c04d0036113c00084710852109c17a8a5b0066001405f893b03ba001c6de403392ae00ca026c01b089e00042388429084e109468282e9019238c401282dd000a041c1048219043e02fc6df893b038a113c238842702be189c11881b7067224f408086c114a205ec09585b9171e01345c5410195862ba459285af14e5032600d844f18ca11c4212801105b209040ba83fd07f2154c304408982460474712400188ca0002018c92b0a6e046c529400582ea041c718400188d211cc00d8463000a319400080fd020e041401882eb0192080c6e8807119da194c014832f181900c6044803081fb31940ba81f304820b6467682030a621a6a044c08905b233b403a82f48113374402f81a88063118c01982f505b209040ba8d81006100ce1748dcb1ba207ec6de403198ca00442bb83f102be0bd411782d90482249c0388b33057a19846e8836f07160e04223838d0d8217c4019803d0aa6253c202804b0112164c2db817b00622d52025c041145900f624684a48067041c632819514b20f140dd830880030014234847318ca00442bb84630036000401982eb03b6080c0d18ced03f6097410e894b181a0c1419a891a8067000400282ad08c611a4239801b07e2057c056818d05ea0b640e980331b0200742b18d9b180e0f2c1f0806500c6044c25481d50d8600f44b28c0f0a2e15e42e08b0b166e023c58b403d83aa05ec2d985b90b56170401e804b129a0404569808f15cd00ce0028001031a118c234803301f9063617481dd0406069a07ec01b015a0fc40af82f5045e0b640e98d5f03aa062c60784b5015a03f20c5c22f02f616cc2d5810100d900f60bd85b70b2600fc01e8ad681d312bc53240b9817229fc1198621157502e6559862114c5012e0258c69068e2bbc3658ba680670004002801b08d2041401982f504061a4c5714033800a0004234846302de12dc056847318ca00442bb82ad02be0ba416c82bb045e00cc4bd8d5f03aa00ac25a80b8805707544bd822f015a05ec2d985b70b3a00ac2c981e701d22e444d48a4a805700b401589828113131c25d8bd0806708bc067801b020a02b40af83ff080a0754044895f0066176405ccc0f0a2e2c742e089c5011e2c3a019c08912be033c1ff81d5045e00ca044c3df0aa500ce056815f02f616dc00d83f10aa60f2c0c581eb12990006002847300360004175813b0066360400e80f10a62018c02e8c7f1972099a019c46900020bac00d8473000a3194101813f078a118c0198c0d02e231fc65c85630a7100ce234800105d6006c002813b040611cc632813f00521a9c197851c80030014234847300360ab423183f102be02b40198d811b36300c603801d081e0f2c1f0806500c6044c2b186d50952253c0e48023046206fc0008965181e15e45ad40018daa05ec2db860b000225342c98423007a2b6a000c17b0b6a166c2d985c10daa00046c880b905ce2eca019c005027e11a42398c650036118c01982e91b96080c04481750d3614c463f80a281130014234847308c600cc174801b020a0aac0f2894280a309341944033827e04ec6328011003615dc156815f05ea0af416c82bb0066103c02882ff005206540448e93089102261c4837f01110146207822f005e02b41f88051081603d459380bb01fb29dc0698ac6810f182c2c9803d1582294c0438abc81eb08bc01780ad02f616cc2db85ab01fa03d40c684af129103d605680f481fb02e44df86cb00d903d62c9803d00db263c0a98a6080a3103c117802f015a0fc40ca869b078a1a9c29083eb08920e6412384a112a201444b280bb0a2e16ac53b8621158d0146117802f015a05ec2d985b50b6e16ac2e0859b00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11242ba87910ed633dc32e8603001e1dd43bd811d0ed6375400186a51d6a0a742b28491032e34e40f482150f09064608e8d830322091406f8193091a39ba0c8c29d169a0912002c005031703fc0aeca811a5102ce20d80fe800b0ba4175822f000900f654d8d21009d00160d382c103160b7401e88a1016620f4450857d0cb617fc02781a9000a2a0463640b3858220f42be865f0b62196c2ff808102ba070c442403d823a13d416e820918960b04224843b0aea06446df8d290096087c10c80b3124e24fc252803d1a2a09a40d981951465062e0d38c4b05820b643308191031633dc32e865b0bf217fc0e081b70387039467541c19196236461987e2836f257453a419189ea155c4a985810cd2199c2ff858919ee08f431f8190834f0b0405f81a7036e18c20d4c1a905be3a2c45941bf99ee197432d86030bfe06a400787d90fc6086c3f441bb8fae13d4172805b102a1fdc40687bb01ca020c4c141b98ee61de41898776836f19a433385f30b1233dc0dac7810f560c4c3d3418b878e062c55541a98352205a0d9c4f5144e0eda0d4c63f1035069e3ce87b70f5a086c3d44195829e063c11e81911a1a129a0c8c8cf074a237a0c7ce57184106363ce83a50f49062e70b88f6830b1d9c3ae874d04361d62027c04f1385045e3a5875709ba19ac33386030b12142464983d48013045c004417b82be1b4a0bcc2d913f5054e2af8280829f1504217413d9bf20762004c163001104ae5148676824b13a4149412385b2353a08ec4770942258422b8da312c5046e0e8836082070b34081411381ba1afa080c14d0b32304a07ec409080619e207bc18f137a081a07ac47b180903a61e083e881930b3c3c040bf8aae1e4a03fc07f087a052a05dcced07f6089205cc2d305aa1da205bc9c500da058c4aa409d950226ea047ca3912422cf2033c06500ce0aaa044c8c3064e0b841db82d308f9021e06b86be810b1dd43c982e10f0501ce09f802880db01b4563406f93622a340a98b1c809f2a7c0a98b3a809b0d1c08c83d6800b360c002404b80e2112404885750876129424580b2807727740a8403598b22e6a018c2e905e22602015c02b024626e2015cb25023e29ca00ec3bb081e00742088e9507c9008e207851b0821007e0928030800f2bec45683ec8003006c0008d65041a11441e185750302050c00f864b098613242668d9b0096008c01a84270852001c01589c718ca1ad40ce84ab137500ae0c0801b000211446b28023005500d62388411182a103a011c0010aea006c6b2818108a2050c00f864b09861324266820d1b36012c09e83c9008a04140b786b5030a008c213846b1a5a38840868653006a271c06783b4806b006c32584c90aea35940c08143098613341068d9b0096082409e815f0e02106c02f8dcb043e154c255820b129e09f40268d15124e00ec0bd8979006900ee4938b3f00750136044804f14ae013453689df013a29a2026c11f1649012e16e80731301008e000801b08a2007c02286b502de08346cd864b099a132426a8143030235942ba815f08e22b14541898102f22a744af82e905ba26140558249052a08bc10489c701ce07440c8819d093e154c0478405067612ac5a2401f8002006c1068d9b003600042288d650302118c011802b003e01344ad818108c6007c011801b00023594228840f078610442b1802b0095013600d800108a2103c1e184110ac6012c177813902ea14e4061825f0d32250a025c2f512860d3c641402b9b7e05d2011c181003600046b2801f0836360422880fe803f000400d846308ca11440a181811aca08341e182eb05d20b74104802302ea10442078d9b1b7e158c6e18181015a006c1f8815f003e08c40158bfb081608844a780f512be08bc04385cf04b628f2015c23112be02b411784a103aa08840c589650a2e363c2d580e8803f257c0c080ad045e0fc40af8627003e12944a882210316259428b85ab01d202e46c740239b02006c000814305ba0ba4175846308ca06046b2820d004607dc118822f0412057c0b789271b0609141348ce900de0014694806100be00f460b802706320ce468a82210096253c6c785931afe2c72011cd810002006c0c0845118ca1a7c0a182dd04120ba4175846308ca3594106857502be10ec0b7804d0a0e085c05980b7005e0214015802318ee17b4412402b81762f8c0e0802a8047249c1178209039e2d2401180bb80ce0c82011cbe30382008a042cd81005e05bc493822f0412057c250894f0442012c2c985b702f62c740428d8e816f05bc06789271b0208bc00d810502be370c35b8d15017e0f3406481c5093e02ec50080b71611032634c89c4817f05bc4938d81045e006c082845102be02fc0e280c9093e1bda064cd15124e08bc05d85d9011e16441ec8daf162102fe68a80cf124e08bc2288c6502be01a434c833b065e254401186af030a02fa059c2190446135a026c2eb030211940b78927000210ec17484631b0208bc00d810508a2319434f814305ba08246b2820d078615d40af84830ac618f420686af1b860ccc0c281f9009a033c4af8069038a06d40ce80bf01761764059858f14d22bf458f85bd1bf502fe4af849f02f600d45c38b85068a2e32059c927045e02ec04783d9160e053c57c408f8bb22732026c927045e08240af821f0446345460584d70842) (ReplayFast.packedGroup 6 0x237a04fc449028e057c0948d9b1a56335402e809f1be224ba095c8d511ee24140e386050bf2178447640b5888202d2056c005015a04ac0a080b782be375418c806100ca0d546948c6d0ca202da0a0c44102be0532095c15f07c203de6ea8d2b00ca0c62056c005015a110422b812b087211046e1815f028203dc0738d4d0caa128c73884db104e0b4c5804141887211046e1815f028203de20780f70ca1053e16b867c82830c2c0738d4d0cb617cc0a0883511a20c4c46541419a9a196c2f9865d0bf2178444781c711b1039e08e8dc305ae09cc66a86790aca0a7c6f880e719b6126a095cd2b01ef019419040ad88920f8422b80ad10ca332c32e85f9061603ae2f0887281c7178447240ad81c629f405640e386160d7427384330c2e162c2fc865f06f21b8c5f040c382ca2b7a059c7250e2a0b1c3884073840601ca01dc2d7027e00ea037c55900dd00160028441016602d644988a11aae199c6208d8508660d7446240b3800a02cc2a08c210caa128c22088950aae13ec43940b394fa15046108655189e361432688c6815b231c2a08ccc80f724b453a403d8c860474061807a800b00f400287670e9a1d64036c2b50ec900f6002803d02521124036844d015a366c20786b10e760c8c6a6865d0bc6187439c40ad81c61cec6a6865b0be61ccc7118730800b00f4094844908ae02b400281430002024c1e18411081e1ac445085550646040c32e85e3113e01be2798484800b02b4002803d08ae04a46cd806f0f2502b6002803d08ae04a4224806d0286000400d86b1081e0c8c056886b1a56050402e809109ba2274441861d0a8a18ac2f186390c9e105416d814e815b0c8c081865d0bc618744348881056a225a036c005007a115c094844900da0f0c6cd8411081e158c19180ad00df035c0378d2a815b1e442a08c210cba178c30e878e80db001401e8457025201b406b8d2b1b3601be02e806f125d01b6071806d0f4e1eac7118601094631ec3d1406d81c601b2037c0771a6d01b62a08c210f121954251865b0be6388c63d879e807b00f439e803d007f22ec39d403d8892115c01e803f0286000404988a100da03fc26d886d0d620b0467b865d10f21bfc240406d89b621b4040887906b60e941bb85f90cba040a01fc03d000a115c01f818511421e4c4368195138a01b406e814900ee03fc16082db19ee1f4432f80830b62056c0b2897480db03fc16082db19ee1f4432f80830b62056c0b1898c807f11243c9806d00de271405988a110da05ec6a6865d0bf602d407f822105d20bac16e80ad041200fa05ac5631ace21e4191839e816703fc16c8ab10fae062c1e3406f80de106a036c7930166312c036806f8cc20b640ca406d938a01b40b18b60807f08bc4af803f00de02d46c7403f807e17d4382403d8892001422b803d01d6050c00086b101ee036c330812b02ab21ac0a7c7cf10ee020c1d289d48257250c1608b0281b7097416d80db126604aa07bc449087605040a7866112861ac42ba82e901ee04742838c9e829f0b6c0aa4103820633da075c4f5031e053c0d280eb0fae19844e2880b0326016a075c9eb04ba03ac4e282e31016214c42782b510b106963fc89c5032b36fc089892e829f063c0c2814f030a0694330819506d6353417286d7123a197c3dc87ff05a603940418e18834b0b640aa4195938a0646172880681d736fc694824500be03aa0c7c791010b02fc48a403d8036155c0428195034a00f40c782e310aa214c4278ebb1ce1063e27a818f0322144c30688b0834b33540a7c14f01661f5c1608b011056220c0728ab0832b155c0d2803d0ff20da201ec80b032a00f20d2c18502aa0b0416c866103762712042c0850f221e240d281a70ed60b546838655094631ec3c341a785b600e46908942834b155c27a81a70b01053e66a82d9083605e2042c557029e1e440428368829f053c0c2c2d704e6084414d81dd19da080c0d2414f8aae069c61486d7123a053c0d48661030a308432e865b0b9217cc0dc82130ed506a616c841b1285069e33486670be616246a681b4832b044c4e241858ede1eac3c087a7055e1e6a002c1850009064e171880b05aa1f1a0c8c2cd1162063a0c2cd271a5500162248005030a045c00086b10941061622481430126045e39d872d0097136c6a6865d0c0638cc3974005809606440028449022e012c160818483231cf4385873b152e0daa0c2c73d16061cea0aec40d081e158c6c3865080971124002844b0786012c0ae8ea51a4e1944208840f091e129434c415d85820b5c16d815d0fae0614450886d10f233dc6178e32830b2c0c3c8880b10d621dc1d289be8097012c41e88a109b606120c5c83d030b308432e860310da38cc43c404b88920014225804b0165045e1e18147028a10ec101802906120d3c353804f9906311c17a404b889200142258185022e047416e82c11606202c02781130096103a08bc7910582136c2bf865d0c06045c66f418588960b0416c866103fe21dc43583a512a5045e3c383a50f0900160028185151213d42c086671ada045a002c4570316001416082e905d60b5c16d8193023a19846ea8449000615d43eb8195032201dc3528eb5053a159424881971a7207a40d388a10fa2085443641a789ea013c171805b10b506467398190832b06540df88a0832b06cc027419393d6)) (q (ReplayFast.packedGroup 6 0x1c7c26f868f04a206843b2847f1c69068626f85810cd6173411d80df0ea1040e16087d50a2a137c06fc55701be355a074c72303860b4427a808d9aae1d8c348866a8117137c39d873d09ea155c045805b0ec5022e27289a4807f00fc39e40438006272c27680031956010c0fe810301da03a2021c4ed1956089c11581a10116023402180ee838b012c3a5417f96f22e0c11a8a3682a7054c0bf888e83870c444d741af88c206ba0e0c2d9086106fe3958723058e1cea0dec56b173906ee3ca873a8373109400e41b7802e31fa0dac91f14d106ce54d8d21138506c60408a868097012c39d4073827601ca0d7c467000906b60cf8a94835336042008d30834b0004658867080a7022c02940b5816a1afa037c55d05c233e433586030bc6136c0de854100de3904721818b0bd206b412a834106c101b60d281a90ece01b426d8d650ec218b43aa406d835206943b3806d0e9906a62ab81a9035e191c25184fb0ea506be2ab81a50a8a10642b341a9835235940d284190aae06bc32486470b12128c64984fb0e8d06be2ab85450acd06a60d48557034a151420c85670ebe35b432441a9835206942ab854508321d4c64684fa83530fbc0d241a7994e1cd20d2c4250e61064e0c9870c8073335412e80391a4205a20cfc45708ca11a42318140832722ec3874015828e005400b40df800615ca00bc01701bd063e00b826e8283005c0a040f7802e03da081c0170205001600b800480e7005c039403b802e00ea074c01701d1036600b80d88313005c5514177802e278a0a4c01707e5048e00b81b081df005c0774091802e1ab2034c01704a5016600b86a280af005c32b4055802e1a82029c017033d012600b8652808f005c31d4045802e0d9a021c017078100a600b8028803301a400bc0430092011c00c8017012219d402a805300ae016400d86830cfe1a1c3448c7b0bbe18d433386850b121104610854b0d01006633a847301220154029805700b21a243438091002e1a0c0c48e70802f012400c8017008a048c0a4840f0896052a0a4c091024619fc0238049008631d422585e6824706042278c64808f0524048805300b2063c023867b024605da0c7c14918e9011e02980590762011c02184431aca08b4127809100aa015c029805902921a24341855f0d0e136c1d0819482ef024402a805700a601640a486890d06157c34384db0742011c0218245049e06520adcd6b0afd052633a847303023192091cd65076102460af8123008601140488c75086e26b2091c45f012305dc02c80530762063c0ad86dd002e19d404881a502be011c00c8043008a064c0d389f515aa26340a4823901061aa434a86d90245069e0d280490086059c526415b834a012402180451796056c1fa8a4502ce064a0c7c05900a605dc1d88049008a069420780430dc21bac0ad83a51492059c63c417782be005c00c814b009201140d2840f0086110c0d38177031e1bac2ef83a11c79063e22181a5031d069e022804314f506962318045008611b453d419589ea14320c9c049008a2eb457583f51769063e024804515ea2f341fa8bd6831b13642a140df81be28140a4418b8aae323467a41858a421c9a056c291015905ee000871e82d308944cd8acc82bb03740b48cbc82b716544fa41558db60332059c1af016503de22c80f682830014238412b8bfa0f4a08eca890e79042660389d8820707f44f340b381660b0a07ec5411add03de22a800481d7075c70440e78e7a1cac170871e81c72024367817b0f2d0016232800481b7047407e40d9823a12e2064c11d14b902fe08e8de68173047406c40b7823a19e205ac11d166102b608e853c813f027c1f7809f0a96308432a8c4f1d41027e3ac84db18861d3a002c0050886027c0568892813f027c0568005088e35646c28ce511ad02b645d809f914200142218895000a111c2a08c210caa313c6728541184219546278d8511b1001604f800506161cec6a6865d0bf21cb42f0872e813f001422b80b5089202dc04f801b0002370c207814310d604a460686b1015a02e443b86631cc902e600080db0cc205bc4a182e905d60a745fd8244813f027c3c880b7816a11240028457017202dc00d80bf1b86359c2aa8914817f0c2c43681030cba17e42f08878817302d42248143016f027c042c0850f2502d60028441016a02dc220889310d602e46278d8510ed02e618585f70bc221da05bc30b016e02e42a08c210cba17e4075886481730c2c2a080b9059a0d8a05cc54109b63084621865d0c4a324445540b7816e234c2a08c210cba17e407140b78a8202e416680b7186a308205cccf70cba17e41cd80b7914a178445740b5800a110404f80b5016e32c400040b7996202dc3c882d30ef902de3c880bf061633dc32e86550bf2128c318879d0f6606341ba40b5800a110404f830b016e000405a80b901921dba05cc001017102d600080b50f22000426d878b19ee19742fc8001047e1db448c8798816f00141f08457016d02d63ce87b70f6633dc3b884e7016902de16b866101fd02d60418c3506f102b61a98be2813f027c00280ad016a057c07b80b6813f00140568457016a370c224815f0872051404f80e7081e0a340ae810900ba34a4676815481cf112421c830b0256039c27a830b0aae160433586690bf217cc0a085e110d5050641b88d70626) (q (ReplayFast.packedGroup 6 0x1cc0108c9700f2004c00f8447062a0c3200fc01300f201cc1df80210286007c38f826104be31fc2948a25033e10b418e401f8286004c00f8419023a0344054874c81a308c40a1850102320474009845b0286007c20c82f30152218c61b80f91d4d007e3ad80d10ecd004e03c813b04060034177819f00261ca4595801e816f06141f380b701e1007e00f8d5301b1007e39180f1003d004e0068143023a067c03c8073077e008409d820318fe3804294872303120f9408c81c5061612b4009400d80f200340cf825d0e3e0994131812100a6027c073873b0776136c311872301de045a090c079001a067c039814319da32c401083bf0a5214c430980471b020c1c209811b8e7a1ccc39a831f0e5901e6177819f00f2014c0a181018e621ccc39d87351d8e1cf203cc2f3089e0044080812902ea07cc6cd80d700f2304c0a8410180da113c00882f3028204e40808069039204640ec8e5903ad04060ed8941003e1c8a07ecd9b1441028e2dd80a281cb057c64089ac81bf0bcc0b6805881b7297c0ac8ae481a70b2c4f9406f8022006a029c73300de1cf2014c4ed1956014c014406f8abe13d439d84db00de2f3a068c74b063e1d7a060c24f0085027e3a2873f0cce1624060874280df1cac26d82cb03ba1cbc037809f022e02f439182c1088e037c39e406f8cde045c05e873d00de1cd4339831701ce155c2a084db1a8617a40c3818b07520e9c08d40bd84fe06fa037c4f50cde19cc39c8ec307ba15042ff8e3b0546155c09b812709ea18ac71c83411c82072c26d806f049e03446c780bd1a86056c17182c105ea06040c940d184ae09642a0855709ea137c31585ff1c7204dc71d834107060d82065c0cb15060eb400c40c995fa2b2c0b08a1081732dfc0d88def136d02d62d48a7a8163382c54e40a989ba03f2050c441088e006c0c0802e813726340b389748107053408080d7029d013e0af81e8809b09ec0144049816a2602009c7670eca004c38e403386ae013a017c449084a001200bc9f700ee005c06b8029037216a461d80a708e234f42b280b8803f066c141400d885a10ac024400b8896113c005800d003e0034227800b06be077c21981f10f6d007e0f287b2801b113c225800b0f42077c3d1400b805e113c225814d055a036c118845d08be116c2c380f707e2007c204840713f2037406a89d1077226640a58e81153a2604058803300d607dc0b280c9013624e453989970a7e16842cf85a5024217bc30585d306560cb421183ab0016003417d82fd09e61564072808306e607d4138851e803f113c225845d08be116c07b89ad07e234846f98e81014202a406b8985003e2a744e8898112e60ee41748163068e0a5453984b503a2034a017c44b089e03dc22f845d03ce35840a680db08b60fc466a89ad1a4237cc74080a102f2017c0548dcb01a2035c4c281a3052a0ee401789d112e6074402641e7880e27e406e80d513322744740839d03cd036e225844f01ee117c05381f703d611740a681fd080e03544fc80db133227444c0839d0582203c408881306b21fd20fec44f01ee117c0fcc0a7135907de4d681e781aa079a0f5c44f01ee029c22f81e901ee113c053845f089626b44fc82c883d303544d641e793f225b20f2c7b10ba2199c2c48cb30f5d077e2278a7d0f4a0d7c219858b0cbe32cc3da41dd8f9e07743e885d10f91077633385890661076602587468193032420189ac8187030c55b89fd02ce2c7a0ebc04b10c105261798058803b067c04840119aca075c6e3814908960f0c0cf846d08de3a34207801d1b8612846cf801113b62f541b88bc48023004443041d78292112c6b2819f0792076423581d7033e2f4c43683a510f1075e2258149033e0f240ec841903ad076622583c31d1a103c6ee8140829305240cf81d88293359408b819f0c96057422583c9020e35941e18001029204340a08a8303ba04a44ec41dd80062a2a0ecc44b1aca057469786bd0ca1074e32189ac82b7136c0ad417f83a605fa061c94702c2030a08ac02d022a363a056c0030159037e06f81ac83af3b240d6418d831a06b208cc04b0e9103d608c80f483ab0a146c08a9e835b226c0eb8829035a216413581d50f1a1cdc1628a7883ab07540ebc1d90caa075c39b41d98946174443a41ad905206b433385890e6e334c44c41ad91321cdc41482d319a639c432e8655111217e46278511112208346b2887f10ce366c07281ad05b23b120ebc89909d6352c684885919621f320eac0010e6d006615482a70031074e57b8a23046628aa0e7c1e10d91073621289ce839301a4025874c838f2a5c39e419d815e07440ce41a180021c8a0cec2371b1d03ae02f80ea83371bb45b382891725016605d80c703f636f40cd819d0176371c03881fb0302016461f8017057d016602c8664833702ec06381fb1b7a32c41fd8cb8817707ec05d8531057d02ee658819b180e018c05d4059828e016421c83c8833708944cd81a10cfa0a5c0cd84a1033e2f720d0c1fb044a01d415f410380ee005a074c71d01161c6c5428c430e2d022e04587350e3a1c5c27f84470f9a0d941de80e90e2a051c26c8d570b8e3b24335830b0832180c125850900ba0e846e740e981161cd438e8ebf03261f34171871b0a9206ec2c2408b8e6a359475f844701160b0408e80e9020600540c98c7f04da) (ReplayFast.packedGroup 6 0x57c0164007801e0054029800719aa1c7c658871d04a213e416b80130e76136c0c0811d05ea15041518d46802b003c029800705ae01cc60980130286067c0c082f51a460aa403484f5001e1cd4080873305621cb418a838e801f1cec26d8007001e067c008844f0e7a13d400a809f030201b40a0855707421cd408b8ca700b6065439882c1018206ea00ac00f000e09cc227818100da050466a82d7031e1c7c0098203182601cc29782f5061e13545058019018a05fa007c007002a027c0068cd50e7a1c7c008807d0e76155c677866b0c06003c53e8718801f003c38f401580da001c008819f00fa1cec39e84f505c60494021871f00060054389811707760fa44e580ed008209740144043800e1cf41718cf50cd6173439d84f5024a01b4008819f09b60acc0f782c1002a1c4c397811719ae010a003c007001a1c8c39d80750e3a06643b2407589ea01d439d8a8500b501d603a872305a2001c00681dc80eb001c00681c309ea023438d406980d2046a037c07908f1015e03e8045002e33ea025cc07144100de06786611962021a00bc017028e05140cf80370792013200bc011002e001c029809313d611b40258d9f002e067c17882ed053614ec13b80908097001c0018441025500de00b819f05da015c15f4017802201bc0238017006e029c03b819f079206da01bcd2100a6230406b819f1301005e03780471a4216a46368061006e005c025403798ce199422183030721005e023819f00de16a40a08d21006e15d44ec8017139d012e160804b038a269c0ec874d09ee016a037c04700fa067c53d8037806e312a023c06f0286021201bc06f0286014a00ec64300f5005639d87310aae069a006c00d1962007400580f7002a000403e802f04ca0bcc052802d989626b200ec01519620034000807d005e0bcc053819f14cd00560208cb1001a000400a8059017601c400e800513ee0134676401d9aee067c20e40159962003407b804103f6117c00a8981003a372c01b8cec803b010417a401588ba117c07b8041196200046cd8c0701ae017403f801507c6349c7668d2902ad00566588c0700ba018c06b80411b36116c07b80151cb601c40c48d28802b0104101400d801a00bc136807d008232c4676827b003a03dc03f801500ee01c422f845d072a26b407b8111099e076200ac27b0296028c0088c4b04da01f43918117002a366c22f802d036a0a1414480c300ea032200ecced04f614ec0208203001a011c00e814a808f0034017826d00822e74676827b00fa32c439180770292022c54d81d5172900360208cb103f6011c0068ced025e04fc17a8095017601d431940958082003402382f50286113c08d84ed0381022e03e8c8500f7013c54d406782be1b5c416404185b60102027c58d1315010616c8006805b0adc004c9f100f5001e00482ed0012117c00482f3008202cc016800702d637240b4402d8012019c4f5814d021e03741e1801c800f01040458007008202cc104800905e63ac404582f100ce01f4098802d037a2e5454f8a3715d62e0c0e880af012e2edc08a8387074e2ec2016c131008202cc104808b00120bc41798eb100ce01f40248add15c227d452f80db023e074411b80af005a026c6c78af5070e0e9c579404980fa059c0cf8a4e80830024033807d09120104022cb9d15ca059c518404182ba0026033808b0012013c02480b3029a025417a8c030082067c21f8035098613240be8044812b019c0458009009e012445b80b300fa09743218094809f022c0548067029a10dc004807d009e288401a825d0ff2038a027c067029a10dc03e80d71182013a054c067029a10dc004808b00fa0bd46018031022634840724095800e15c4193407b93fe2ae2024c07d003e230469080d701fd01060a686970a4e14bc21c8048801301ec004808b008211740d789d88083019c045814d1baa0b74004807b0082116c040c19f13b10106104807d000a05040188295153a0ee44e882eb087a002c1178347130a0e544dd8337133201040408db7135a2a046f9408180ca017418d8c6d12be06744b6407b80ce01f46c08c0701ae230469380888013019c16e821f1a42044c0438081041201f417480c301ca01f40d9807b142a0a1c4c58165001227d2047c00b08a5022e39d809f0e4609ac033807d0a9a0b1c26d809f038e326a033c00100a6113c000805300ce06040d082c10e761cbc27b806d02820e844c84067811e022c00081a10026060417a806700a60044036873b19a2196c2eb805303021cec2a68013013e09ac17a82a30516065c01181070e76027c71880d3044a1c4a011c6e9004a0384011408f8002113c029408b800202f40d040858022014a03ec0850f2100ce0bd871f05ae080c0d2871f0116060416b8203096601f42398073000609cc265813b061e1acc6588425014205044e580950066055a045c01b0e3d013613c804c8113248c047407983c203aa01dc1430075011e16c80de802b050c00a40458002022201ccd21135900be16c8038803f2cb451881651739004e03c800d0026045c04f80e903da022c39d81bb0e5e107c0d640138286004c1798079001a01cc09d801f005e0efc10182ef00da113c0a0804505fe3034206840f16560a640d44045877e3a8c05b401f8042325c1018447008a0c541cb84c500da011c15f4013801a)))) (q (q (ReplayFast.packedGroup 5 0x24010814117be01ec06e800f00290086010800700fa00a403d8009014d00860038d2e802b00540a54007800e007616b804e800f002401980070052080c039813b007e000400d8cb1031e001433880010006006c21280a1060e1a2a002c021007e000413a80030302042c086810502820014705898101e606240aa822c800f0074003803f0002048c00d400780fa001c014800905e2029c643807a803b0ba4003c007001f00a416b8009007e000403e801705da067c007807b13f236044ec400f807e00046d4800e800f00a400b8009001a001c0c18181014a00fc03e80138106004c15f859901ba01140ee82cf00cd004e03e800d002e09ec0ae801300a2015a003c00d0052002417a803d000e09cc027802f0039001e00680090db61ca40cf820300520afc02185631b82007400d8006803b007403e40438996111424c805503c611c41a68ea700f601f201ec00905ea080c07d402f990e2a643284029833e117c004803f08e6002c03e8c4b03f1003e017803e8013014c03e8cd50aee00a4179825d05d631fc29480430092003c01f8147086e012c07e804d144204d44e584ef007a00240c681c2801f012466a802905d60974021826105e6003c029807d1be60024028c051007d0126021802905e6014c03e8c3b00f5005603880770029010e01482eb00a6035412e82f3033e288401f402f93b200b602d8c068053067c01780410052005c0248053008601bc01780410052005c0248053008600fc01680d513b100a6024802f007e0b04007805319aa080400580f70a8215f432e86550bc6128c03481470052091413481ab0dfe054c5238487113d00a6636806100ba301c09e802880d300fc029808e80930bb4017c05300fa31fc13d801f002e067c0a5807100ee00540ae8550803f080c0298cd50402117c17a80691b9631b2007c06d001e012466a8053007e00bc0058043033e007c0318108803f0124036803f0016014c0078c3f19aa20ac01781dd059e007c17580431ac2080423c806f80ee052c06b807480db003c024805300da01dc03789290482052c06b845300eb020401f406f80da003c03b80530dbd01b6029807d001e0124625845300f501a603782f4803f014c03e8c7f0206007a007c053001e01f202dc05d18d90126029807d001e0122029ccd5009f000401f404980fa057466a803f005e0bb463f827b1d62374c0a58077011e026c02480da8087335401f8001048227e4016ccd5000201f4047804e805300fc69089ba802b057c01f807b01aa03fa007c00f00270644450400f802e33540af803f01ee051c0078d211b8a31b402e8c070139003e22f80f70896) (ReplayFast.packedGroup 4 0xac0108071005100ae0cf8981003a011c0cf8eb9004a25b44c0847302be0bac54e82e9130a02ac11b8a59052a01ac04c85a10bba0744000827f033e00ac152401f8306067c04e806100be017449d80c700e2007c2398047004200a60128eb914b100860cf801d000e00d200fc05d0ca2018402f893b018e005603e819f1359004e072807a801f005c0a640098012003c0cf815f007e002c625801305e6074a009c15f001e00fc0058c4b0012067c0098015014a117c4d64015840600fc22e800703060bd401a845b1806035c0998003096608140538189006d004e0af800f007e002c625819f000e0b5c00a805d0306004a00ac15f001e00fc0058c4b0012067c05289ad08be003a004c00f08be057c0cf8cd5001e00fc0058c4b000e002402e8013980e00e454e4009801e004c01f815f033e3354175800b1896010410080071ba22a7460380631be6022413480088027003c0cf8007003e093c179825d04c200fc6e889c10171003e0cf815f001e004c03d80d51a5e05040068007016200fa009c15f014e003c0cf815f19aa3484003802d153a00fa007c03f002e057c00382ed05e200346e981bd01063ac2004c03f094a12a46e88065180e2a72003c009001e001c014816b007e0bcc03e801705da0bc402c8012801f001c03e8029002e)) (q (ReplayFast.packedGroup 3 0x35400880d7002e04b46cc8171004e009400e80531962001401940178776158c14780cd015a0bd200ac001001a04a40e6800b02ba050427883a1033e36040018c99061618440d6400d802a001c0058001039a05040cf800c802b001c0058001039a0504207834b0022035c0cf81b901e639dc0298022801b02d403e40018002001e22f818100fa002400740018002003400b80070299003600f80011be6002c6258014800f007c0cf800d000e374454e40018042067c239801b005205bc1f8800104fe011c0af801f004a00644b9898100620bac14a80f51309006603b8241008205dc0658019084e0502014c04708e6) (q (ReplayFast.packedGroup 2 0x142bb80251b3214d4269800b02820e840cf800319320c2c1dd83af01de005c175804104921a3c4a286110f9a09444024017839e348a002c01500020734005800d02ba05040cf8d81000604a464c80d50022035c00289cb070a00ec05f400580020734005800d02ba05040cf8d81000604a464c83510776) (ReplayFast.packedGroup 1 0x1f80070006006c03e8c4b0002002400781730025000e00a8001039a002c006815d028204a40cf8d810006326406a816f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18643 : (runProg 6 (evenMask 217) (s18643,get4 s18643 0) p18643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s18643 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5213 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),(R Z6937 u95 95),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2225,Z3707⟩,⟨⟨Z228,(R (R Z5468 u27 27) u91 91),Z228,Z228⟩,⟨Z1290,(R Z7098 u95 95),Z1290,Z1290⟩,Z2585,Z4084⟩,⟨⟨(R Z518 u27 27),(R (R Z5806 u114 114) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1692 65),(R Z7407 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2821 53),(R Z4643 u126 126)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z6744 u46 46),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1959,(R (R Z7656 u46 46) u95 95),Z1959,Z1959⟩,(R (R Z3232 u47 47) u64 64),(R Z4950 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5313 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R Z6967 u46 46),Z1120,Z1120⟩,(R u60 Z2258 60),Z3776⟩,⟨⟨(R Z329 u103 103),(R (R (R (R Z5508 u27 27) u91 91) u126 126) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1340,(R (R Z7143 u52 52) u95 95),Z1340,Z1340⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z4186 u127 127)⟩,⟨⟨(R u4 Z561 4),(R Z6094 u52 52),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u114 114),Z7438,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u121 Z2930 121),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨Z901,Z6798,Z901,Z901⟩,⟨Z2030,(R (R Z7764 u46 46) u52 52),Z2030,Z2030⟩,Z3385,(R Z5004 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5389 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,Z7016,Z1165,Z1165⟩,(R u112 Z2375 112),Z3837⟩,⟨⟨(R u68 Z365 68),(R Z5580 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1500,Z7197,Z1500,Z1500⟩,(R u117 Z2739 117),(R (R (R Z4326 u27 27) u91 91) u103 103)⟩,⟨⟨(R u77 Z640 77),(R Z6394 u52 52),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u4 Z1827 4),Z7462,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u60 (R u57 Z2947 57) 60),(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R Z968 u91 91),(R (R Z6852 u46 46) u95 95),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2119 121),(R Z7806 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498,Z5080⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5444 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),(R Z7051 u52 52),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u112 Z2491 112),Z3879⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5724 u103 103) u127 127),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1568,(R Z7245 u47 47),Z1568,Z1568⟩,(R u53 Z2758 53),Z4480⟩,⟨⟨Z710,(R (R Z6694 u46 46) u52 52),Z710,Z710⟩,⟨(R u53 Z1887 53),(R (R Z7486 u47 47) u52 52),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z3013 57),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u68 Z1013 68),Z6888,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2180,Z3586,(R (R Z5147 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z6942 u46 46),Z1076,Z1076⟩,Z2234,Z3719⟩,⟨⟨Z251,(R (R (R Z5475 u27 27) u91 91) u114 114),Z251,Z251⟩,⟨Z1305,(R Z7114 u46 46),Z1305,Z1305⟩,Z2639,(R Z4118 u127 127)⟩,⟨⟨(R Z540 u91 91),(R Z5830 u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1706,(R Z7414 u95 95),Z1706,Z1706⟩,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6752,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1967,(R Z7665 u52 52),Z1967,Z1967⟩,Z3331,(R (R Z4957 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5321 u27 27) u91 91) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z6978 u46 46),Z1125,Z1125⟩,(R u112 Z2275 112),Z3786⟩,⟨⟨Z334,(R Z5533 u103 103),Z334,Z334⟩,⟨(R u96 Z1432 96),(R Z7163 u46 46),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R (R Z2717 u120 120) u124 124),(R Z4212 u103 103)⟩,⟨⟨(R u68 Z574 68),(R Z6222 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,(R Z7444 u95 95),Z1782,Z1782⟩,(R u121 Z2934 121),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R Z916 u114 114),(R Z6820 u95 95),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u56 Z2040 56),(R Z7776 u95 95),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3418,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5396 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1179 u95 95),(R Z7024 u47 47),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R (R Z2399 u78 78) u126 126),Z3859⟩,⟨⟨(R u68 Z372 68),(R Z5670 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1508,Z7202,Z1508,Z1508⟩,(R u117 Z2744 117),(R (R (R Z4346 u27 27) u91 91) u114 114)⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z6514,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u68 Z1848 68),Z7469,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2951 57),(R Z4841 u78 78)⟩,⟨⟨(R u4 Z976 4),Z6863,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),(R Z7823 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3531,(R (R (R Z5091 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5449 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,(R Z7073 u95 95),Z1235,Z1235⟩,(R u128 (R u112 Z2496 112) 128),Z3883⟩,⟨⟨Z462,(R (R (R Z5742 u103 103) u114 114) u127 127),Z462,Z462⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z7261 u46 46) u95 95),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2762 53),(R Z4518 u103 103)⟩,⟨⟨(R u77 Z732 77),Z6719,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u117 Z1914 117),(R Z7520 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z4905⟩,⟨⟨Z1023,Z6896,Z1023,Z1023⟩,Z2185,Z3606,(R Z5164 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5266 u103 103) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R Z6950 u95 95),Z1098,Z1098⟩,Z2238,Z3732⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5482 u27 27) u91 91) u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1320,(R Z7124 u46 46),Z1320,Z1320⟩,Z2648,Z4134⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5862 u114 114) u126 126) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1729,Z7423,Z1729,Z1729⟩,(R u57 Z2917 57),(R Z4752 u78 78)⟩,⟨⟨(R u65 Z845 65),Z6781,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,(R Z7676 u52 52),Z1972,Z1972⟩,Z3352,(R (R (R Z4964 u27 27) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5338 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z6998 u47 47),Z1129,Z1129⟩,(R (R (R Z2318 u13 13) u46 46) u47 47),Z3806⟩,⟨⟨(R u4 Z341 4),(R Z5545 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1452,(R (R Z7170 u47 47) u52 52),Z1452,Z1452⟩,(R u53 Z2725 53),(R (R Z4254 u27 27) u91 91)⟩,⟨⟨(R u68 Z583 68),Z6302,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1794,(R Z7453 u95 95),Z1794,Z1794⟩,(R u121 Z2938 121),(R (R (R Z4803 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z941 u27 27),(R Z6827 u52 52),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7784 u47 47) u95 95),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3456,(R Z5034 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5420 u27 27) u91 91) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u56 Z1186 56),(R (R Z7034 u47 47) u52 52),(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2440,Z3866⟩,⟨⟨Z387,(R Z5679 u127 127),Z387,Z387⟩,⟨Z1518,Z7219,Z1518,Z1518⟩,(R u117 Z2749 117),(R (R (R Z4367 u27 27) u91 91) u127 127)⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z6642 u47 47),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u68 Z1857 68),(R Z7475 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2982 121),(R (R (R Z4853 u78 78) u103 103) u114 114)⟩,⟨⟨(R u4 Z987 4),(R Z6870 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2157 u46 46),(R Z7835 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3548,(R (R (R Z5101 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z5455 u27 27) u91 91) u103 103),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1256 u27 27),Z7077,(R Z1256 u27 27),(R Z1256 u27 27)⟩,(R u112 Z2502 112),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z487 u78 78),(R Z5766 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z7275 u47 47),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2806,(R (R Z4551 u103 103) u127 127)⟩,⟨⟨(R u77 Z744 77),Z6726,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1937,(R Z7576 u52 52),Z1937,Z1937⟩,(R u57 (R u53 Z3122 53) 57),(R Z4920 u127 127)⟩,⟨⟨(R u53 Z1041 53),Z6907,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2189,Z3639,(R (R Z5193 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5283 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z6959,Z1110,Z1110⟩,Z2242,Z3739⟩,⟨⟨Z302,(R (R (R (R Z5497 u27 27) u91 91) u114 114) u126 126),Z302,Z302⟩,⟨Z1336,(R Z7135 u52 52),Z1336,Z1336⟩,Z2661,Z4154⟩,⟨⟨(R u4 Z554 4),Z6042,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1760,(R Z7430 u46 46),Z1760,Z1760⟩,(R u57 Z2926 57),(R Z4760 u78 78)⟩,⟨⟨Z882,(R Z6790 u47 47),Z882,Z882⟩,⟨Z1976,(R (R Z7730 u47 47) u52 52),Z1976,Z1976⟩,Z3359,(R Z4991 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5372 u103 103) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z7007 u52 52) u95 95),Z1146,Z1146⟩,(R u77 Z2328 77),Z3828⟩,⟨⟨(R u4 Z351 4),(R Z5558 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1472 u13 13),Z7192,(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u53 Z2735 53),Z4284⟩,⟨⟨Z595,(R Z6333 u46 46),Z595,Z595⟩,⟨(R Z1814 u103 103),(R (R Z7457 u46 46) u95 95),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2943 121),(R (R (R Z4808 u27 27) u78 78) u91 91)⟩,⟨⟨Z956,(R Z6844 u46 46),Z956,Z956⟩,⟨(R u57 Z2095 57),Z7797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472,(R (R Z5058 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u56 Z1198 56),(R Z7044 u95 95),(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R u112 Z2484 112),Z3875⟩,⟨⟨(R u65 Z421 65),(R (R Z5716 u103 103) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1528 96),Z7232,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u56 (R u53 Z2754 53) 56),(R Z4418 u127 127)⟩,⟨⟨Z669,(R Z6673 u46 46),Z669,Z669⟩,⟨Z1871,(R Z7480 u47 47),Z1871,Z1871⟩,(R u60 (R u57 Z3001 57) 60),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6878 u46 46) u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2173,(R (R Z7844 u46 46) u52 52),Z2173,Z2173⟩,Z3581,(R Z5137 u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z5463 u27 27) u91 91) u103 103) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z7084,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z493,Z5791,Z493,Z493⟩,⟨(R u1 Z1663 1),Z7399,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 (R u53 Z2810 53) 56),(R Z4617 u127 127)⟩,⟨⟨(R Z780 u48 48),Z6733,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1949 u46 46),(R (R Z7602 u47 47) u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z3179 u46 46) u64 64),Z4928⟩,⟨⟨(R u117 Z1056 117),Z6933,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2219,Z3675,(R (R Z5208 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5214 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),Z6939,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2228,Z3710⟩,⟨⟨Z248,(R (R (R Z5471 u27 27) u91 91) u126 126),Z248,Z248⟩,⟨Z1299,(R Z7103 u46 46),Z1299,Z1299⟩,Z2613,Z4088⟩,⟨⟨Z523,(R Z5810 u127 127),Z523,Z523⟩,⟨(R u65 Z1694 65),(R Z7408 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2822 53),(R Z4647 u127 127)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z6745 u47 47),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1961,(R (R Z7657 u47 47) u95 95),Z1961,Z1961⟩,(R Z3233 u64 64),(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5315 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R Z6968 u47 47),Z1122,Z1122⟩,(R Z2264 u48 48),Z3778⟩,⟨⟨(R Z330 u103 103),(R Z5530 u126 126),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1394,(R Z7154 u46 46),Z1394,Z1394⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),Z4190⟩,⟨⟨(R u4 Z563 4),Z6110,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,Z7439,Z1765,Z1765⟩,(R u121 Z2931 121),(R (R (R Z4784 u27 27) u78 78) u91 91)⟩,⟨⟨Z911,(R Z6809 u95 95),Z911,Z911⟩,⟨Z2031,(R (R Z7766 u47 47) u52 52),Z2031,Z2031⟩,Z3388,(R (R Z5010 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5391 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,Z7017,Z1174,Z1174⟩,(R u112 Z2376 112),Z3839⟩,⟨⟨(R u68 Z366 68),(R (R Z5586 u126 126) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1505,(R Z7198 u46 46),Z1505,Z1505⟩,(R u117 Z2740 117),(R (R Z4330 u27 27) u91 91)⟩,⟨⟨(R u77 Z641 77),(R Z6442 u52 52),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u4 Z1831 4),Z7463,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u60 (R u57 Z2948 57) 60),(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R Z969 u91 91),(R (R Z6853 u47 47) u95 95),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2121 121),(R Z7810 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3503,(R Z5086 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5445 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),Z7069,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u128 (R u112 Z2492 112) 128),Z3880⟩,⟨⟨Z440,(R (R Z5730 u103 103) u126 126),Z440,Z440⟩,⟨Z1569,(R Z7248 u95 95),Z1569,Z1569⟩,(R u53 Z2759 53),Z4482⟩,⟨⟨Z711,(R (R Z6702 u47 47) u52 52),Z711,Z711⟩,⟨(R u117 Z1903 117),Z7506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3039 121),(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6889,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2182,Z3589,(R Z5156 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5233 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z6943 u47 47),Z1077,Z1077⟩,Z2235,Z3727⟩,⟨⟨Z264,(R (R Z5476 u27 27) u91 91),Z264,Z264⟩,⟨Z1310,(R Z7115 u47 47),Z1310,Z1310⟩,Z2645,(R Z4120 u127 127)⟩,⟨⟨Z541,(R Z5831 u127 127),Z541,Z541⟩,⟨Z1712,Z7418,Z1712,Z1712⟩,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R (R Z4736 u27 27) u78 78) u91 91)⟩,⟨⟨(R u1 Z819 1),(R Z6760 u46 46),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1968,(R Z7669 u46 46),Z1968,Z1968⟩,Z3337,(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5325 u27 27) u91 91) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,(R Z6979 u47 47),Z1126,Z1126⟩,(R u112 Z2279 112),Z3787⟩,⟨⟨(R u4 Z335 4),(R (R Z5536 u103 103) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7164 u47 47),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),Z4214⟩,⟨⟨(R u68 Z577 68),(R Z6226 u52 52),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,(R Z7449 u46 46),Z1787,Z1787⟩,(R u121 Z2935 121),(R (R (R Z4799 u27 27) u78 78) u91 91)⟩,⟨⟨Z917,Z6823,Z917,Z917⟩,⟨(R Z2052 u48 48),(R (R Z7778 u46 46) u95 95),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3422,(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5411 u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1180 u95 95),(R Z7025 u52 52),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u112 Z2428 112),Z3860⟩,⟨⟨(R u68 Z373 68),(R Z5671 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1509,(R Z7206 u95 95),Z1509,Z1509⟩,(R u117 Z2745 117),(R (R (R Z4362 u27 27) u91 91) u126 126)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z6526 u52 52),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u68 Z1851 68),(R Z7470 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2952 57),(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R u4 Z978 4),Z6864,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2136,(R Z7824 u47 47),Z2136,Z2136⟩,Z3534,(R (R Z5093 u27 27) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5452 u27 27) u91 91) u126 126),Z175,Z175⟩,⟨(R u57 Z1242 57),Z7074,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u128 (R u112 Z2497 112) 128),Z3884⟩,⟨⟨Z464,(R (R Z5746 u103 103) u127 127),Z464,Z464⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z7262 u47 47) u95 95),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u53 Z2763 53),(R Z4520 u103 103)⟩,⟨⟨(R u77 Z733 77),Z6720,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u117 Z1917 117),(R Z7527 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u53 Z1027 53),(R Z6897 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2186,Z3610,(R Z5170 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5267 u103 103) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z6952,Z1100,Z1100⟩,Z2239,Z3733⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5486 u27 27) u91 91) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1325,(R Z7126 u52 52),Z1325,Z1325⟩,Z2649,(R Z4146 u103 103)⟩,⟨⟨Z546,(R (R Z5868 u126 126) u127 127),Z546,Z546⟩,⟨Z1734,(R Z7425 u95 95),Z1734,Z1734⟩,(R u57 Z2918 57),(R (R (R Z4753 u27 27) u78 78) u91 91)⟩,⟨⟨(R u65 Z851 65),Z6787,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1973,(R Z7693 u46 46),Z1973,Z1973⟩,Z3353,(R (R (R Z4965 u27 27) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5339 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z7003 u95 95),Z1134,Z1134⟩,(R (R (R Z2319 u13 13) u46 46) u47 47),Z3823⟩,⟨⟨(R u4 Z345 4),(R Z5550 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1469,Z7189,Z1469,Z1469⟩,(R u53 Z2728 53),Z4258⟩,⟨⟨(R u68 Z586 68),Z6306,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1799,(R Z7454 u95 95),Z1799,Z1799⟩,(R u121 Z2940 121),(R (R (R Z4804 u27 27) u78 78) u91 91)⟩,⟨⟨Z944,Z6834,Z944,Z944⟩,⟨Z2083,(R (R Z7785 u52 52) u95 95),Z2083,Z2083⟩,Z3469,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5421 u27 27) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u56 Z1189 56),Z7038,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R (R Z2453 u103 103) u127 127),Z3868⟩,⟨⟨(R u1 Z389 1),(R Z5686 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1519,Z7221,Z1519,Z1519⟩,(R u117 Z2750 117),Z4374⟩,⟨⟨Z663,(R Z6646 u52 52),Z663,Z663⟩,⟨(R u68 Z1859 68),(R Z7476 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z4857 u78 78) u103 103) u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z6871 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2159 u46 46),(R (R Z7837 u46 46) u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3550,(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5456 u27 27) u91 91) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R Z7078 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 (R u53 Z2512 53) 57),(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z488 u78 78),(R Z5767 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7280 u47 47),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4552 u103 103) u127 127)⟩,⟨⟨(R u77 Z746 77),(R Z6727 u46 46),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1940,(R Z7586 u52 52),Z1940,Z1940⟩,(R u57 (R u53 Z3123 53) 57),Z4921⟩,⟨⟨(R u53 Z1043 53),(R Z6913 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2191,Z3641,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5284 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6960,Z1114,Z1114⟩,(R u60 Z2245 60),Z3756⟩,⟨⟨Z304,(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),Z304,Z304⟩,⟨Z1337,(R Z7139 u95 95),Z1337,Z1337⟩,Z2662,Z4158⟩,⟨⟨(R u4 Z555 4),Z6050,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1761 u114 114),(R Z7431 u47 47),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2927 57),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨Z885,(R Z6791 u52 52),Z885,Z885⟩,⟨Z1978,(R (R Z7737 u46 46) u95 95),Z1978,Z1978⟩,Z3373,(R Z5000 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5380 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,Z7009,Z1153,Z1153⟩,(R u77 Z2330 77),Z3829⟩,⟨⟨(R u4 Z352 4),(R Z5564 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u77 Z1479 77),(R Z7193 u95 95),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u53 Z2736 53),(R Z4306 u126 126)⟩,⟨⟨(R u77 Z637 77),(R Z6334 u46 46),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1818,(R (R Z7458 u47 47) u95 95),Z1818,Z1818⟩,(R u121 Z2944 121),(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126)⟩,⟨⟨(R Z964 u91 91),(R Z6845 u47 47),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2112 121),(R Z7800 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3488,(R Z5071 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5429 u27 27) u91 91) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1203 u32 32),Z7048,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u128 (R u112 Z2486 112) 128),Z3876⟩,⟨⟨(R u65 Z422 65),(R Z5717 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1537 96),Z7233,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u56 (R u53 Z2755 53) 56),(R Z4470 u103 103)⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z6678 u47 47),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u53 Z1874 53),(R Z7481 u52 52),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u60 (R u57 Z3002 57) 60),(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6879 u46 46) u52 52),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2174,(R (R Z7846 u47 47) u52 52),Z2174,Z2174⟩,Z3582,(R Z5139 u103 103)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5464 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z7087,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u117 Z2551 117) 121),Z4056⟩,⟨⟨(R Z514 u27 27),(R Z5794 u126 126),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),Z7400,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2817 53),(R Z4619 u127 127)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6734,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1951,Z7637,Z1951,Z1951⟩,(R Z3180 u64 64),(R Z4935 u126 126)⟩,⟨⟨(R u117 Z1058 117),Z6934,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2220,Z3684,(R (R Z5210 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1069 117),Z6940,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2230,Z3712⟩,⟨⟨Z249,(R (R (R Z5472 u27 27) u91 91) u127 127),Z249,Z249⟩,⟨Z1300,(R Z7109 u95 95),Z1300,Z1300⟩,(R Z2634 u52 52),Z4092⟩,⟨⟨Z526,(R (R Z5816 u126 126) u127 127),Z526,Z526⟩,⟨(R u65 Z1698 65),(R Z7409 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2845 117),(R Z4707 u127 127)⟩,⟨⟨Z811,(R Z6746 u52 52),Z811,Z811⟩,⟨Z1962,Z7661,Z1962,Z1962⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5316 u27 27) u91 91) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z6975,Z1123,Z1123⟩,(R u112 Z2269 112),Z3780⟩,⟨⟨(R Z332 u103 103),(R Z5531 u127 127),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7159 u46 46),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R (R Z2715 u114 114) u120 120),(R (R Z4194 u27 27) u91 91)⟩,⟨⟨(R u4 Z564 4),(R Z6153 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1771,(R Z7440 u46 46),Z1771,Z1771⟩,(R u121 Z2932 121),(R Z4785 u78 78)⟩,⟨⟨(R Z913 u114 114),(R Z6814 u46 46),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u56 Z2033 56),(R Z7770 u95 95),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3390,(R (R Z5011 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5392,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1176 u95 95),(R Z7019 u47 47),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2379,Z3854⟩,⟨⟨(R u68 Z367 68),(R (R Z5661 u103 103) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1506,(R Z7199 u47 47),Z1506,Z1506⟩,(R u117 Z2741 117),(R (R Z4336 u27 27) u91 91)⟩,⟨⟨(R u77 Z644 77),(R Z6480 u46 46),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u4 Z1833 4),(R Z7466 u52 52),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u60 (R u57 Z2949 57) 60),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨Z970,(R (R Z6854 u52 52) u95 95),Z970,Z970⟩,⟨(R u121 Z2123 121),(R (R Z7813 u46 46) u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5446 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),Z7070,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u128 (R u112 Z2494 112) 128),Z3881⟩,⟨⟨Z459,(R (R Z5731 u103 103) u127 127),Z459,Z459⟩,⟨Z1573,(R Z7254 u47 47),Z1573,Z1573⟩,(R u53 Z2760 53),(R Z4490 u114 114)⟩,⟨⟨Z713,Z6716,Z713,Z713⟩,⟨(R u117 Z1905 117),(R Z7510 u52 52),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z4893 u78 78) u114 114) u127 127)⟩,⟨⟨(R u68 Z1016 68),Z6890,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2183,Z3591,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5256 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,(R Z6944 u52 52),Z1087,Z1087⟩,Z2236,Z3729⟩,⟨⟨Z270,(R (R (R Z5479 u27 27) u91 91) u126 126),Z270,Z270⟩,⟨Z1316,(R Z7116 u52 52),Z1316,Z1316⟩,Z2646,Z4126⟩,⟨⟨(R Z543 u91 91),(R (R Z5837 u126 126) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1720,(R Z7419 u46 46),Z1720,Z1720⟩,(R (R u56 Z2883 56) u64 64),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z6761 u47 47),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1970,Z7673,Z1970,Z1970⟩,Z3341,(R (R (R Z4960 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,(R Z6983 u95 95),Z1127,Z1127⟩,(R u112 Z2281 112),Z3789⟩,⟨⟨(R u4 Z339 4),(R (R Z5540 u103 103) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,(R (R Z7167 u46 46) u47 47),Z1447,Z1447⟩,(R u53 Z2721 53),(R Z4230 u114 114)⟩,⟨⟨(R u68 Z580 68),Z6294,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1790,(R Z7450 u47 47),Z1790,Z1790⟩,(R u121 Z2936 121),(R (R (R Z4801 u27 27) u78 78) u91 91)⟩,⟨⟨Z924,(R Z6825 u46 46),Z924,Z924⟩,⟨(R u112 Z2067 112),(R (R Z7779 u47 47) u95 95),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3424,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5417 u126 126) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1181 u95 95),(R Z7028 u47 47),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u112 Z2431 112),Z3861⟩,⟨⟨(R u68 Z379 68),Z5672,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1510,(R Z7212 u47 47),Z1510,Z1510⟩,(R u117 Z2747 117),(R (R (R Z4364 u27 27) u91 91) u126 126)⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z6562 u52 52),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u68 Z1853 68),(R Z7472 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2953 57),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u4 Z982 4),(R Z6865 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2138,(R (R Z7827 u46 46) u47 47),Z2138,Z2138⟩,Z3540,(R (R (R Z5096 u27 27) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5453 u27 27) u91 91) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1253 57),Z7075,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u128 (R u112 Z2499 112) 128),Z3885⟩,⟨⟨Z476,(R (R (R Z5752 u103 103) u126 126) u127 127),Z476,Z476⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z7263 u52 52) u95 95),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2789 117),(R (R Z4547 u103 103) u126 126)⟩,⟨⟨(R u77 Z735 77),(R Z6722 u95 95),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R Z1919 u103 103),(R Z7574 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4910 u103 103)⟩,⟨⟨(R u53 Z1032 53),(R Z6898 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2187,Z3613,(R Z5171 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5275 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z6956 u47 47),Z1101,Z1101⟩,Z2240,Z3735⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5487 u27 27) u91 91) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1328,(R Z7133 u46 46),Z1328,Z1328⟩,Z2658,(R Z4148 u103 103)⟩,⟨⟨(R u4 Z548 4),Z5970,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1743,Z7428,Z1743,Z1743⟩,(R u57 Z2921 57),(R Z4754 u78 78)⟩,⟨⟨Z859,Z6788,Z859,Z859⟩,⟨Z1974,(R (R Z7702 u47 47) u95 95),Z1974,Z1974⟩,Z3355,(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5362 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z7005 u46 46) u95 95),Z1135,Z1135⟩,(R (R Z2320 u13 13) u46 46),Z3826⟩,⟨⟨(R u4 Z346 4),Z5551,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1470 u13 13),Z7190,(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R u53 Z2729 53),Z4274⟩,⟨⟨(R u68 Z587 68),Z6326,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1805,(R Z7455 u95 95),Z1805,Z1805⟩,(R u121 Z2941 121),(R (R (R Z4805 u27 27) u78 78) u91 91)⟩,⟨⟨Z947,(R Z6835 u46 46),Z947,Z947⟩,⟨(R u57 Z2086 57),(R (R Z7788 u47 47) u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470,(R (R Z5046 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5422 u27 27) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u56 Z1192 56),Z7041,(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u112 Z2481 112),Z3873⟩,⟨⟨(R u65 Z415 65),(R (R Z5707 u126 126) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1520,(R Z7224 u47 47),Z1520,Z1520⟩,(R u117 Z2751 117),Z4386⟩,⟨⟨Z664,(R Z6662 u47 47),Z664,Z664⟩,⟨(R u68 Z1860 68),(R Z7477 u52 52),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2999,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z6872 u52 52),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2161 u46 46),(R (R Z7838 u46 46) u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3557,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z5458 u27 27) u91 91) u103 103) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R Z7079 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z491 u78 78),(R Z5782 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z7287 u46 46) u47 47),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u56 (R u53 Z2808 53) 56),Z4560⟩,⟨⟨(R Z756 u95 95),(R Z6728 u47 47),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1945 u46 46),(R Z7599 u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4922 u27 27) u91 91)⟩,⟨⟨Z1044,(R Z6914 u47 47),Z1044,Z1044⟩,Z2198,Z3645,(R Z5197 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5290 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z6964,Z1115,Z1115⟩,(R u60 Z2252 60),Z3763⟩,⟨⟨Z306,(R (R (R Z5501 u27 27) u91 91) u126 126),Z306,Z306⟩,⟨Z1338,(R (R Z7141 u46 46) u95 95),Z1338,Z1338⟩,Z2663,(R Z4166 u114 114)⟩,⟨⟨(R u4 Z557 4),Z6054,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u114 114),(R Z7432 u52 52),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2928 57),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z891,Z6795,Z891,Z891⟩,⟨Z1984,(R (R Z7738 u47 47) u95 95),Z1984,Z1984⟩,Z3382,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5381 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z7013 u47 47),Z1155,Z1155⟩,(R u77 Z2336 77),Z3830⟩,⟨⟨(R u4 Z353 4),(R Z5565 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u77 Z1481 77),Z7194,(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u117 Z2737 117),(R (R Z4314 u27 27) u91 91)⟩,⟨⟨(R u77 Z638 77),(R Z6338 u47 47),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u4 Z1822 4),(R (R Z7459 u52 52) u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2945 121),(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127)⟩,⟨⟨Z966,(R Z6846 u52 52),Z966,Z966⟩,⟨(R u121 Z2115 121),(R Z7801 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3489,Z5074⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5430 u27 27) u91 91) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1210 96),(R Z7049 u46 46),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u128 (R u112 Z2488 112) 128),Z3877⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5719 u103 103) u114 114),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z7235 u47 47),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u56 (R u53 Z2756 53) 56),(R Z4472 u103 103)⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z6682 u52 52),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u53 Z1879 53),(R (R Z7483 u46 46) u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3010 57),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u68 Z1010 68),Z6884,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2178,(R (R (R Z7849 u46 46) u47 47) u52 52),Z2178,Z2178⟩,Z3583,(R Z5140 u103 103)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z5465 u27 27) u91 91),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1282 u91 91),(R Z7091 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2581 u52 52),(R (R Z4062 u27 27) u91 91)⟩,⟨⟨Z515,(R Z5795 u127 127),Z515,Z515⟩,⟨(R u1 Z1674 1),(R Z7402 u95 95),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u53 Z2818 53),(R Z4626 u114 114)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6740,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1954,(R Z7641 u52 52),Z1954,Z1954⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R u117 Z1059 117),Z6935,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2221,Z3691,(R (R (R Z5211 u27 27) u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5220 u27 27) u91 91) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z6941,Z1070,Z1070⟩,Z2233,Z3713⟩,⟨⟨Z250,(R (R Z5473 u27 27) u91 91),Z250,Z250⟩,⟨Z1302,Z7112,Z1302,Z1302⟩,(R Z2635 u52 52),(R Z4116 u126 126)⟩,⟨⟨Z532,(R (R Z5826 u114 114) u126 126),Z532,Z532⟩,⟨(R u65 Z1700 65),Z7411,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6751,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,Z7662,Z1965,Z1965⟩,Z3317,(R (R (R Z4955 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5318 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,Z6976,Z1124,Z1124⟩,(R u112 Z2273 112),Z3784⟩,⟨⟨(R Z333 u103 103),(R Z5532 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u96 Z1431 96),(R Z7160 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R (R Z2716 u114 114) u124 124),Z4206⟩,⟨⟨(R u4 Z566 4),(R Z6162 u52 52),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1773,(R Z7442 u52 52),Z1773,Z1773⟩,(R u121 Z2933 121),(R (R Z4797 u78 78) u126 126)⟩,⟨⟨(R Z914 u114 114),Z6818,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u56 Z2036 56),(R Z7771 u95 95),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3413,(R Z5019 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5395 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1177 u95 95),(R Z7020 u52 52),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u112 Z2385 112),Z3858⟩,⟨⟨(R u68 Z371 68),(R (R Z5662 u103 103) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1507,(R Z7200 u52 52),Z1507,Z1507⟩,(R u117 Z2742 117),(R (R Z4338 u27 27) u91 91)⟩,⟨⟨(R u77 Z645 77),(R Z6486 u52 52),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u4 Z1836 4),Z7468,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u60 (R u57 Z2950 57) 60),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R u4 Z973 4),(R Z6861 u52 52),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R Z7821 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3519,(R (R Z5088 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5448 u27 27) u91 91) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1231 u120 120),Z7071,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u112 Z2495 112),Z3882⟩,⟨⟨Z461,(R (R (R Z5741 u103 103) u114 114) u126 126),Z461,Z461⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7259 u95 95),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u53 Z2761 53),(R Z4506 u126 126)⟩,⟨⟨Z722,Z6718,Z722,Z722⟩,⟨(R u117 Z1907 117),(R Z7518 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R (R Z4903 u78 78) u126 126) u127 127)⟩,⟨⟨Z1018,(R Z6892 u95 95),Z1018,Z1018⟩,Z2184,Z3595,(R Z5163 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5260 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z6946,Z1088,Z1088⟩,Z2237,Z3730⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5480 u27 27) u91 91) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1317,Z7123,Z1317,Z1317⟩,Z2647,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R Z544 u91 91),(R (R Z5856 u114 114) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1726,(R Z7421 u52 52),Z1726,Z1726⟩,(R u57 Z2914 57),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6762 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,(R Z7674 u46 46),Z1971,Z1971⟩,Z3351,(R (R Z4961 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5329 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R Z6992 u95 95),Z1128,Z1128⟩,(R (R Z2316 u46 46) u47 47),Z3801⟩,⟨⟨(R u4 Z340 4),(R (R Z5541 u103 103) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1448,(R (R Z7168 u46 46) u52 52),Z1448,Z1448⟩,(R u53 Z2724 53),(R Z4250 u127 127)⟩,⟨⟨(R u68 Z581 68),Z6298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1793,(R Z7451 u52 52),Z1793,Z1793⟩,(R u121 Z2937 121),(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103)⟩,⟨⟨(R Z938 u27 27),(R Z6826 u47 47),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u112 Z2071 112),(R (R Z7783 u46 46) u95 95),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3428,(R Z5030 u114 114)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5419 u27 27) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,(R (R Z7031 u46 46) u47 47),Z1182,Z1182⟩,(R u112 Z2434 112),Z3862⟩,⟨⟨Z384,(R Z5678 u126 126),Z384,Z384⟩,⟨Z1517,Z7215,Z1517,Z1517⟩,(R u117 Z2748 117),(R (R (R Z4366 u27 27) u91 91) u127 127)⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z6622 u52 52),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u68 Z1854 68),Z7474,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2955 57),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨(R u4 Z984 4),Z6869,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2151,(R Z7834 u47 47),Z2151,Z2151⟩,Z3547,(R (R (R Z5100 u27 27) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5454 u27 27) u91 91) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1254 57),Z7076,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u128 (R u112 Z2500 112) 128),(R (R (R Z3989 u27 27) u78 78) u91 91)⟩,⟨⟨Z482,(R Z5759 u126 126),Z482,Z482⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7267,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z4549 u103 103) u127 127)⟩,⟨⟨(R u77 Z742 77),Z6724,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1924,(R Z7575 u47 47),Z1924,Z1924⟩,(R u57 (R u53 Z3116 53) 57),(R Z4919 u126 126)⟩,⟨⟨(R u53 Z1038 53),Z6906,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2188,Z3620,(R (R Z5192 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5276 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z6957 u52 52),Z1107,Z1107⟩,Z2241,Z3738⟩,⟨⟨Z301,(R (R (R Z5494 u27 27) u91 91) u114 114),Z301,Z301⟩,⟨Z1335,(R Z7134 u47 47),Z1335,Z1335⟩,Z2660,Z4150⟩,⟨⟨(R u4 Z551 4),(R Z6022 u52 52),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1749,Z7429,Z1749,Z1749⟩,(R u57 Z2922 57),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨Z864,(R Z6789 u46 46),Z864,Z864⟩,⟨Z1975,Z7706,Z1975,Z1975⟩,Z3357,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5371 u103 103) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R Z7006 u47 47) u95 95),Z1137,Z1137⟩,(R u77 Z2325 77),Z3827⟩,⟨⟨(R u4 Z347 4),(R Z5557 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1471 u13 13),Z7191,(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R u53 Z2732 53),Z4282⟩,⟨⟨(R u68 Z590 68),Z6330,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1813 u103 103),(R Z7456 u95 95),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2942 121),(R (R (R (R Z4807 u27 27) u78 78) u91 91) u114 114)⟩,⟨⟨Z950,(R Z6839 u95 95),Z950,Z950⟩,⟨(R u57 Z2089 57),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471,(R (R Z5056 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5423 u27 27) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u56 Z1195 56),Z7042,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u128 (R u112 Z2483 112) 128),Z3874⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5715 u103 103) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u96 Z1527 96),(R Z7225 u52 52),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2752 117),(R Z4398 u114 114)⟩,⟨⟨Z666,(R Z6666 u52 52),Z666,Z666⟩,⟨(R u68 Z1863 68),(R Z7479 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4866 u78 78) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z6874 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2166,(R (R Z7843 u46 46) u47 47),Z2166,Z2166⟩,Z3566,(R Z5136 u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R (R Z5462 u27 27) u91 91) u103 103) u126 126),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u121 Z1271 121),(R Z7080 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4018 u78 78)⟩,⟨⟨(R Z492 u78 78),(R (R Z5788 u126 126) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1659,(R (R Z7290 u47 47) u52 52),Z1659,Z1659⟩,(R u56 (R u53 Z2809 53) 56),(R Z4598 u114 114)⟩,⟨⟨Z758,(R Z6729 u52 52),Z758,Z758⟩,⟨(R Z1948 u46 46),(R (R Z7601 u46 46) u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 (R u117 Z3149 117) 121),Z4927⟩,⟨⟨(R u117 Z1053 117),(R Z6915 u52 52),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2212 u47 47),Z3671,(R Z5206 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5291 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z6966,Z1119,Z1119⟩,(R u60 Z2256 60),Z3775⟩,⟨⟨Z328,(R (R (R Z5502 u27 27) u91 91) u127 127),Z328,Z328⟩,⟨Z1339,(R (R Z7142 u47 47) u95 95),Z1339,Z1339⟩,Z2665,(R Z4182 u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z6066 u95 95),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1763 u114 114),(R Z7435 u95 95),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2929 57),(R (R (R Z4769 u27 27) u78 78) u91 91)⟩,⟨⟨Z895,Z6796,Z895,Z895⟩,⟨(R Z1998 u47 47),(R (R Z7763 u46 46) u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3384,(R Z5002 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5388 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,(R Z7014 u52 52),Z1158,Z1158⟩,Z2342,Z3833⟩,⟨⟨(R u68 Z361 68),(R Z5579 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1495 u95 95),Z7196,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u117 Z2738 117),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u77 Z639 77),(R Z6342 u52 52),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u4 Z1825 4),Z7461,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2946,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R Z967 u91 91),(R Z6850 u95 95),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2117 121),(R Z7805 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3495,(R Z5077 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5443 u27 27) u91 91) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),(R Z7050 u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u128 (R u112 Z2490 112) 128),Z3878⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5723 u103 103) u126 126),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1567,(R Z7239 u95 95),Z1567,Z1567⟩,(R u56 (R u53 Z2757 53) 56),Z4478⟩,⟨⟨Z705,(R (R Z6690 u46 46) u47 47),Z705,Z705⟩,⟨(R u53 Z1885 53),(R (R Z7484 u46 46) u52 52),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3011 57),(R (R Z4881 u78 78) u126 126)⟩,⟨⟨(R u68 Z1012 68),Z6886,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2179,Z3585,(R (R Z5146 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1288,(R Z7093 u52 52),Z1288,Z1288⟩,(R Z2582 u52 52),(R Z4080 u103 103)⟩,⟨⟨(R Z517 u27 27),(R (R Z5805 u114 114) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1689 65),Z7405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2820 53),(R Z4641 u126 126)⟩,⟨⟨(R u96 Z790 96),Z6743,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1955,(R Z7643 u95 95),Z1955,Z1955⟩,(R (R Z3182 u46 46) u64 64),Z4938⟩,⟨⟨(R u117 Z1062 117),Z6936,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2224,Z3696,(R (R Z5212 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18643 ok18643)
