import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22417 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139647037456496) (lf 286739) (lf 286739)) (node (lf 96218744414351) (lf 9371972923417646891086) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 882802288551657498) (lf 114912656949392) (lf 114912656949392)) (lf 1007707)) (node (node (lf 81605370723237347941498886) (lf 138546787385388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015777091763) (lf 124809469132820) (lf 105015777091763) (lf 105015777091763)) (node (lf 1024077) (lf 972880885416919088) (lf 1024077) (lf 1024077)) (lf 3375405)) (node (node (lf 5973155865) (lf 9371873829932193398836) (lf 5973155865) (lf 5973155865)) (node (lf 21475229728) (lf 124808529952848) (lf 21475229728) (lf 21475229728)) (lf 909387) (lf 3457381)) (node (node (lf 96218610196643) (lf 9298086856935755857978) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302214667) (lf 846759203250028564) (lf 5302214667) (lf 5302214667)) (lf 811059) (lf 98965107114036))) (node (node (node (lf 172037) (lf 98962489376812) (lf 172037) (lf 172037)) (node (lf 3288702993) (lf 119854284406874) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587207) (lf 846773497706709024) (lf 48934106587207) (lf 48934106587207)) (lf 1720444884832141422)) (node (node (lf 3288604689) (lf 837765194645454894) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 124809065988122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843875) (lf 7969930289725995352120) (lf 843875) (lf 843875)) (lf 3178809)) (node (node (lf 12684894349) (lf 1135006070466281524) (lf 12684894349) (lf 12684894349)) (node (lf 125907840311491) (lf 6493974566855176880140) (lf 125907840311491) (lf 125907840311491)) (lf 2056363) (lf 3539313)) (node (node (lf 7046766631) (lf 9298185936127558189114) (lf 7046766631) (lf 7046766631)) (node (lf 7315497029) (lf 972880883537870868) (lf 7315497029) (lf 7315497029)) (lf 2007157) (lf 1144016568994218042))) (node (node (node (lf 79791760605869320014184452) (lf 102261024309292) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 138546787516512) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 122058542678048) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 10134659219) (lf 1135002771931267118) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 1022418281489170468) (lf 12416622745) (lf 12416622745)) (node (lf 9003074085041039229092) (lf 999913479639531588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 794657) (lf 927841585239539766) (lf 794657) (lf 794657)) (node (lf 127008023044291) (lf 792711602964217870) (lf 127008023044291) (lf 127008023044291)) (lf 138554371768524) (lf 3359103)) (node (node (lf 15637881001) (lf 981896875395989580) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758551622) (lf 6494001593950499291158) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523800631) (lf 117656804655190))) (node (node (node (lf 5033271307) (lf 113256140750892) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995749) (lf 1022405085873045518) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374549144) (lf 8560118002699601379364) (lf 119311374549144) (lf 119311374549144)) (lf 3162391)) (node (node (lf 118209782145171) (lf 837768493180338228) (lf 118209782145171) (lf 118209782145171)) (node (lf 139100906021045) (lf 1022431476434206768) (lf 139100906021045) (lf 139100906021045)) (lf 57731273498665) (lf 3473751)) (node (node (lf 88255274378863047984037892) (lf 1026920778115612726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 8560117990604973473806) (lf 7047159881) (lf 7047159881)) (lf 17114718383) (lf 810743599498428462)) (node (node (lf 11068532859376786292748) (lf 1135019264605814860) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8781587041621250719886) (lf 122058542596118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577798361) (lf 7516979205)))) (node (node (node (node (lf 1138823) (lf 927837185984806956) (lf 1138823) (lf 1138823)) (node (lf 131404458745999) (lf 981902372954128470) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 14899707930) (lf 6107619411) (lf 6107619411)) (lf 2056411)) (node (node (lf 927820697673220230) (lf 1144039658134208556) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 124807187447830) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699579599) (lf 972881984928546864) (lf 140202699579599) (lf 140202699579599)) (lf 3522861)) (node (node (lf 14563877015) (lf 981883681256456244) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1022435875822960708) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3506535)) (node (node (lf 100617059360931) (lf 9371909862027747311674) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 103364025335828) (lf 14698520779) (lf 14698520779)) (lf 2007267) (lf 1135007169977434117))) (node (node (node (lf 1220741) (lf 1144013269854748716) (lf 1220741) (lf 1220741)) (node (lf 11879694504) (lf 9371972930014716657754) (lf 11879694504) (lf 11879694504)) (node (lf 103367511405016791359471638) (lf 7969786161343779700768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114718399)) (node (node (lf 10805715087) (lf 7600977388355065577518) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1022408385615937568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859779) (lf 114361961513040) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 12617777300) (lf 837769592691966006) (lf 12617777300) (lf 12617777300)) (node (lf 1026930679425286276) (lf 104466222252044) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194661) (lf 3473779)) (node (node (lf 3825606697) (lf 9371981919621785370682) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 792716001010728982) (lf 114912724033677) (lf 114912724033677)) (lf 958565) (lf 112156629106693))) (node (node (node (lf 1646727) (lf 1135009369000722476) (lf 1646727) (lf 1646727)) (node (lf 12282388643) (lf 1144039658134306916) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 7969876233336327274528) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 14161207443) (lf 1035923579323858990) (lf 14161207443) (lf 14161207443)) (node (lf 1414197357163462682) (lf 1022431475628900388) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 65427989127207) (lf 3342663)) (node (node (lf 2886000675) (lf 963870382258569270) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 122055320354830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584211023) (lf 3473791)) (node (node (lf 3959791659) (lf 9298140910026889052236) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 7305703369191469744150) (lf 122609573945543) (lf 122609573945543)) (lf 2023655) (lf 1035947767908483077))) (node (node (node (lf 13624254603) (lf 117654187327532) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 936826794463068174) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453853434066) (lf 6789194543922755797030) (lf 137453853434066) (lf 137453853434066)) (lf 3490079)) (node (node (lf 963870386017198214) (lf 9371783757939645825076) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015911309487) (lf 124807187726392) (lf 105015911309487) (lf 105015911309487)) (lf 15638257893) (lf 3391835)) (node (node (lf 810740302977712260) (lf 1135007169977909302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 122058542530574) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992464) (lf 1035923578652311557)) (node (node (lf 26941189316623) (lf 963883577471844430) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 7969930271034297679894) (lf 1712209) (lf 1712209)) (lf 2007257) (lf 138547525812320)))) (node (node (node (node (lf 1204363) (lf 1026916379263352876) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 1135024762163822678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 127556100358170) (lf 14698569923) (lf 14698569923)) (lf 16980549869)) (node (node (lf 1187857) (lf 138546787516460) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1044959918186889238) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943790286) (lf 999913478297354288) (lf 139652943790286) (lf 139652943790286)) (lf 3506479)) (node (node (lf 12416458905) (lf 9371927873127721943092) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 1022435876628267088) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 3457387)) (node (node (lf 6715398561535624495238) (lf 9298140900131284402234) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 999887088138846228) (lf 13893197963) (lf 13893197963)) (lf 2023635) (lf 963872583899070522))) (node (node (node (lf 188423) (lf 1026920777309929516) (lf 188423) (lf 188423)) (node (lf 11879645328) (lf 1135026961187209306) (lf 11879645328) (lf 11879645328)) (node (lf 119311441748119) (lf 999900283083882528) (lf 119311441748119) (lf 119311441748119)) (lf 2089213)) (node (node (lf 11879456909) (lf 927837187193028654) (lf 11879456909) (lf 11879456909)) (node (lf 3825639465) (lf 124807321747488) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076773038304280644) (lf 972885284268736580) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875)) (node (node (lf 2214813719) (lf 9371783759039157452854) (lf 2214813719) (lf 2214813719)) (node (lf 56630687899719) (lf 5903624714399380570126) (lf 56630687899719) (lf 56630687899719)) (lf 8389501029) (lf 3187075)) (node (node (lf 11879653543) (lf 8412643151291691417676) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 122055857225750) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007269) (lf 1035940073541779532))) (node (node (node (lf 1384593) (lf 981896874993221676) (lf 1384593) (lf 1384593)) (node (lf 6863008549520194945170) (lf 1022405085738827788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 999913477223612448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 10182836929063844724740) (lf 6863008549512073887796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559979) (lf 1022431475763118118) (lf 105016045559979) (lf 105016045559979)) (lf 135805324288167) (lf 3457359)) (node (node (lf 12013838499) (lf 981884781841825846) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 7231844330904412749838) (lf 5436416071) (lf 5436416071)) (lf 7449927727) (lf 95666571690028)) (node (node (lf 11745452171) (lf 112157703012428) (lf 11745452171) (lf 11745452171)) (node (lf 122609439695047) (lf 7674674279463350894614) (lf 122609439695047) (lf 122609439695047)) (lf 17114783959) (lf 1135026961925505114))) (node (node (node (lf 1155085) (lf 119853210615852) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 124804502077460) (lf 134702322458773) (lf 134702322458773)) (node (lf 794715) (lf 936853187238428710) (lf 794715) (lf 794715)) (lf 3227941)) (node (node (lf 2214797335) (lf 8412634130898297126964) (lf 2214797335) (lf 2214797335)) (node (lf 105015844192430) (lf 1022435875017654328) (lf 105015844192430) (lf 105015844192430)) (lf 15638241449) (lf 3375457)) (node (node (lf 1026919682362613892) (lf 8043699252721969889338) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564335817) (lf 999907978457432078) (lf 14564335817) (lf 14564335817)) (lf 13577312604388730732592) (lf 1144009971924451374)) (node (node (lf 11142328842320922066958) (lf 981897975981359182) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434513) (lf 1044957169407819798) (lf 62127843434513) (lf 62127843434513)) (lf 16443449529) (lf 126452763590758)))) (node (node (node (node (lf 1597587) (lf 837768490630152236) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 1135024762163953750) (lf 3288719405) (lf 3288719405)) (node (lf 729109) (lf 127558247841818) (lf 729109) (lf 729109)) (lf 1720444884832141422)) (node (node (lf 5435957263) (lf 9297969756748374245422) (lf 5435957263) (lf 5435957263)) (node (lf 135802505322663) (lf 124806918242330) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510223393) (lf 122058408656952) (lf 6510223393) (lf 6510223393)) (lf 3424565)) (node (node (lf 50031738707987) (lf 1144013269855109172) (lf 50031738707987) (lf 50031738707987)) (node (lf 6778560579) (lf 1044959922616074328) (lf 6778560579) (lf 6778560579)) (lf 1958059) (lf 3441009)) (node (node (lf 1384489) (lf 102262098362426) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 999895884231999508) (lf 44535388921869) (lf 44535388921869)) (lf 1859795) (lf 102262098051077))) (node (node (node (lf 1237127) (lf 918836583665713196) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1144039658134208608) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 122058408460320) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 14027202705) (lf 981880383795314734) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 1022435873407041568) (lf 12416639157) (lf 12416639157)) (node (lf 130307766132901) (lf 972891881472720976) (lf 130307766132901) (lf 130307766132901)) (lf 3440961)) (node (node (lf 157232310435854) (lf 8412634131997808754742) (lf 157232310435854) (lf 157232310435854)) (node (lf 98531217821735768226848774) (lf 855766402102116366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315497005) (lf 3416479)) (node (node (lf 12416524453) (lf 963882476886474828) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027648652) (lf 7231844335302459260950) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16443547829) (lf 981897977524863054))) (node (node (node (lf 1646761) (lf 112157702848556) (lf 1646761) (lf 1646761)) (node (lf 11363716797751741530148) (lf 1022431474018287628) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510288983) (lf 6789194542823244169252) (lf 6510288983) (lf 6510288983)) (lf 3293453)) (node (node (lf 1237015) (lf 9297978767246163886132) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261226) (lf 138001327194160) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 9076843046387410583718) (lf 3342673)) (node (node (lf 1351717) (lf 1035927976699232310) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 846773496498749454) (lf 5973286981) (lf 5973286981)) (lf 17114718439) (lf 125353386082348)) (node (node (lf 26941055082509) (lf 9298185946023162839116) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 122058408378390) (lf 131405532684431) (lf 131405532684431)) (lf 16577650871) (lf 125353386082400))) (node (node (node (lf 13758472331) (lf 1144034160575987756) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 124807187431444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1024091) (lf 104466222546992) (lf 1024091) (lf 1024091)) (lf 3227943)) (node (node (lf 3825410069) (lf 8043708256622689763380) (lf 3825410069) (lf 3825410069)) (node (lf 139650796011694) (lf 124807724630084) (lf 139650796011694) (lf 139650796011694)) (lf 1007725) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 9371864826031473524794) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 999917874062229518) (lf 5302231115) (lf 5302231115)) (lf 958515) (lf 98962489376773)) (node (node (lf 97318524477583) (lf 113257214640206) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 936836688792256538) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 15638143161) (lf 1144040757645852677))))) (node (node (node (node (node (lf 548899) (lf 810743593928343596) (lf 548899) (lf 548899)) (node (lf 105015105904783) (lf 1035941171509903438) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 972874282441244698) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 113811198713999) (lf 139646433230892) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107957927) (lf 1044959918052671508) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245099727) (lf 122058408591408) (lf 122610245099727) (lf 122610245099727)) (lf 3391789)) (node (node (lf 10268893333) (lf 8486466143189543338036) (lf 10268893333) (lf 10268893333)) (node (lf 175925618933792) (lf 127558584090728) (lf 175925618933792) (lf 175925618933792)) (lf 909355) (lf 3408231)) (node (node (lf 100616656707747) (lf 963872581281824826) (lf 100616656707747) (lf 100616656707747)) (node (lf 6107521035) (lf 999881590580625428) (lf 6107521035) (lf 6107521035)) (lf 679987) (lf 1144013269854748677))) (node (node (node (lf 303109) (lf 1026919677798285356) (lf 303109) (lf 303109)) (node (lf 7583703085) (lf 1135026961187078234) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 855780696961450016) (lf 48934106488855) (lf 48934106488855)) (lf 17114783967)) (node (node (lf 5436088337) (lf 837765195719196718) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 15235530778) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 811043) (lf 999913478834225208) (lf 811043) (lf 811043)) (lf 3277113)) (node (node (lf 12684796045) (lf 1144013269855240244) (lf 12684796045) (lf 12684796045)) (node (lf 125907840344261) (lf 7674566187574735667212) (lf 125907840344261) (lf 125907840344261)) (lf 1663147) (lf 3359091)) (node (node (lf 3288670245) (lf 9371972912422530613306) (lf 3288670245) (lf 3288670245)) (node (lf 5167947789) (lf 882809990501924884) (lf 5167947789) (lf 5167947789)) (lf 8389566565) (lf 927853682484691020))) (node (node (node (lf 1187975) (lf 1026922976333217836) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 139646433362016) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 1044939577892864032) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 12013707411) (lf 1144009971320225838) (lf 12013707411) (lf 12013707411)) (node (lf 833265998702641304) (lf 124807187562532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9003056068993060733092) (lf 999913479773749318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227973)) (node (node (lf 6509830169) (lf 8486430115492035936310) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 104463134310414) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 8412697194487219961932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551566) (lf 6789194535126662774806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7986798679) (lf 1035945571099918422))) (node (node (node (lf 1812062219) (lf 113257214492716) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995733) (lf 1022413881966198798) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388194831515674) (lf 104466222448676) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 819738705199775878) (lf 8412553066105004310580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16980091067) (lf 1022435874480783408) (lf 16980091067) (lf 16980091067)) (lf 62129454243913) (lf 3490135)) (node (node (lf 88255274414891845003001860) (lf 9298185933928534933558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 104466222268430) (lf 13490512069) (lf 13490512069)) (lf 16040714415) (lf 837765197262700590)) (node (node (lf 11068532857727317475340) (lf 1144026463994773580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125297806) (lf 1044939577221775382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577798329) (lf 7516979207)))) (node (node (node (node (lf 1204359) (lf 963865983540641836) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 981902374027870294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 114361960628250) (lf 14698602707) (lf 14698602707)) (lf 2056379)) (node (node (lf 7600842263877932630150) (lf 126451354222636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802505339063) (lf 1022424877619511318) (lf 135802505339063) (lf 135802505339063)) (node (lf 1144036915530088654) (lf 122058542809136) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3359023)) (node (node (lf 10805780629) (lf 8412697181293080428596) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 124809469526084) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3539303)) (node (node (lf 127005338427555) (lf 981886979791339578) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 6493974571253223391252) (lf 13758980235) (lf 13758980235)) (lf 2007251) (lf 1135007169977434119))) (node (node (node (lf 1351813) (lf 837769590141796396) (lf 1351813) (lf 1351813)) (node (lf 97318457376912) (lf 1035947768579670106) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104419007622332438) (lf 999895885037305888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114587327)) (node (node (lf 11879456911) (lf 918829987938271278) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 1022413883174158368) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 118760008024152) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 12617777292) (lf 8412553067204515938358) (lf 12617777292) (lf 12617777292)) (node (lf 1026932878448541828) (lf 936853185493598220) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389533805) (lf 3539315)) (node (node (lf 7046832169) (lf 1135009369001164858) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 104463671181334) (lf 130306155323533) (lf 130306155323533)) (lf 7852564533) (lf 112156629106695))) (node (node (node (lf 1187973) (lf 1144016568389681196) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 1135033558256975974) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 8560172043696106668064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 945853788350218387) (lf 9298194936729743179822) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1414197357163397146) (lf 1022435873675477028) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 57731273252903) (lf 3359055)) (node (node (lf 87650737709102135901454371) (lf 8486466144289054965814) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 1044913185855062030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584210991) (lf 3506559)) (node (node (lf 3959808043) (lf 9371927886321861476428) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 7674638250666331865110) (lf 114912858267791) (lf 114912858267791)) (lf 2023639) (lf 119855828041818))) (node (node (node (lf 11476787339) (lf 1026938369496236076) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 1022431474152505358) (lf 134702591025317) (lf 134702591025317)) (node (lf 137453853434058) (lf 846773498109362214) (lf 137453853434058) (lf 137453853434058)) (lf 3359011)) (node (node (lf 963870385950048390) (lf 7600977391653600460852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200551866551) (lf 124807321944120) (lf 140200551866551) (lf 140200551866551)) (lf 15638257865) (lf 3490139)) (node (node (lf 1026913085091496068) (lf 1144014369366868022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 1044939576684904462) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510992432) (lf 1035923580867362862)) (node (node (lf 11142328842871013457958) (lf 9298122896727891165262) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53331750412365) (lf 999913476552523798) (lf 53331750412365) (lf 53331750412365)) (lf 2007225) (lf 139647037456480)))) (node (node (node (node (lf 1335435) (lf 1135002771930857516) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 1144031961552781398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 972891874627551258) (lf 14698569875) (lf 14698569875)) (lf 16980484285)) (node (node (lf 1140973581) (lf 139646433361964) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841239) (lf 124805307432986) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652943757518) (lf 999917876343930928) (lf 139652943757518) (lf 139652943757518)) (lf 3522863)) (node (node (lf 14563942553) (lf 1035926877187604532) (lf 14563942553) (lf 14563942553)) (node (lf 14161633475) (lf 124809469624400) (lf 14161633475) (lf 14161633475)) (lf 1941675) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 9371927876426256826426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 8560009907512451268628) (lf 14698504387) (lf 14698504387)) (lf 2023603) (lf 981886982408585274))) (node (node (node (lf 319495) (lf 100063074762796) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1144034160576168026) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 104466222415904) (lf 122610110881991) (lf 122610110881991)) (lf 2081020)) (node (node (lf 14026940557) (lf 9298086850338686091310) (lf 14026940557) (lf 14026940557)) (node (lf 3825639449) (lf 1022424878290599968) (lf 3825639449) (lf 3825639449)) (node (lf 107598678076773038304280612) (lf 972891881338503248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 2214813711) (lf 7600977392753112088630) (lf 2214813711) (lf 2214813711)) (node (lf 56630687948871) (lf 846758103335731214) (lf 56630687948871) (lf 56630687948871)) (lf 7315693645) (lf 3219847)) (node (node (lf 12416524455) (lf 927853680941187148) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 6125039690877872898070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007221) (lf 112159246647372))) (node (node (node (lf 1646737) (lf 112156629106732) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 124807187365900) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 8560226086891635212320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149)) (node (node (lf 12147925139) (lf 7600878312461798129716) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648939) (lf 1044959919260631078) (lf 103916399648939) (lf 103916399648939)) (lf 128108608413863) (lf 3490127)) (node (node (lf 11476983971) (lf 9298140897932261146678) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 7674566188674247294990) (lf 5973286983) (lf 5973286983)) (lf 8523735119) (lf 102263641554988)) (node (node (lf 12550758563) (lf 1135019264605683788) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 999900282412793878) (lf 113813078204559) (lf 113813078204559)) (lf 17114783927) (lf 1144034161180262490))) (node (node (node (lf 9887652990688889487364) (lf 1026940568519524396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857885867424759972) (lf 1022405086275698708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510305357) (lf 846777896827027504) (lf 6510305357) (lf 6510305357)) (lf 3260709)) (node (node (lf 3825410071) (lf 8486421107193269551156) (lf 3825410071) (lf 3825410071)) (node (lf 1144019321196298414) (lf 124809469427768) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1049465172316979368) (lf 3408225)) (node (node (lf 1368103) (lf 918836585008037946) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 7969930266636251168782) (lf 15638077641) (lf 15638077641)) (lf 974965) (lf 837768495797583924)) (node (node (lf 105015240155307) (lf 9298140911126400680014) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192781) (lf 792721498568917018) (lf 62128917192781) (lf 62128917192781)) (lf 1908953) (lf 126452897808486)))) (node (node (node (node (lf 1597603) (lf 918833285130780716) (lf 1597603) (lf 1597603)) (node (lf 62125695688749) (lf 1144031961552912470) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973254165) (lf 855774099891585056) (lf 5973254165) (lf 5973254165)) (lf 1720444884832141422)) (node (node (lf 2214731789) (lf 7600896323561772761134) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 15235252250) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 936853188446388280) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 50031738707979) (lf 9371972909123995729972) (lf 50031738707979) (lf 50031738707979)) (node (lf 6778593349) (lf 127558584352872) (lf 6778593349) (lf 6778593349)) (lf 1859787) (lf 3457393)) (node (node (lf 2751782949) (lf 1135009369001033786) (lf 2751782949) (lf 2751782949)) (node (lf 5436448837) (lf 104466222317588) (lf 5436448837) (lf 5436448837)) (lf 1859763) (lf 102262098051079))) (node (node (node (lf 1368199) (lf 927843783054671916) (lf 1368199) (lf 1368199)) (node (lf 3959840803) (lf 126451354222688) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 891817190561988640) (lf 135804250415255) (lf 135804250415255)) (lf 3416479)) (node (node (lf 1204243) (lf 9298140893534214635566) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 1044959918857977888) (lf 12416639145) (lf 12416639145)) (node (lf 134705812644005) (lf 122059750883408) (lf 134705812644005) (lf 134705812644005)) (lf 3473729)) (node (node (lf 1318945) (lf 918834387058524214) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 7231799294908138962958) (lf 127007486189767) (lf 127007486189767)) (lf 16980484325) (lf 3441021)) (node (node (lf 15637749925) (lf 963882477960216652) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 7674566193072293806102) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 113258758144078))) (node (node (node (lf 7379454317793767374980) (lf 1135019264605519916) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716796102272647188) (lf 1044959917515800588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691792317210438467608) (lf 846773497975144484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211535)) (node (node (lf 5838921751) (lf 9371765743541136310324) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450858) (lf 124807321878576) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 9076870067985174806694) (lf 3359063)) (node (node (lf 55528357404707) (lf 100063075106870) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047028805) (lf 855780695753490446) (lf 7047028805) (lf 7047028805)) (lf 16040911055) (lf 126450682658821)) (node (node (lf 11068262641749675245580) (lf 9371972922318135263308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131406606491791) (lf 882809990636142614) (lf 131406606491791) (lf 131406606491791)) (lf 2023657) (lf 126450683084805))) (node (node (node (lf 918813498284261508) (lf 125351037239340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 1022424877485293588) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 882808892869345328) (lf 794701) (lf 794701)) (lf 3260711)) (node (node (lf 5972893717) (lf 927840485727911988) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 124809066807384) (lf 3825606689) (lf 3825606689)) (lf 893003) (lf 3375461)) (node (node (lf 88859811120682653817520134) (lf 927843784262795322) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 1044957168870948878) (lf 6107537483) (lf 6107537483)) (lf 974947) (lf 98962489376775)) (node (node (lf 105015240155279) (lf 1135020364117311566) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791199944) (lf 122056528363546) (lf 114912791199944) (lf 114912791199944)) (lf 1108019664322756792) (lf 138547525812336))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837765192095219756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105872015) (lf 1135020364117442638) (lf 105015105872015) (lf 105015105872015)) (node (lf 712787) (lf 122057602236442) (lf 712787) (lf 712787)) (lf 2072827)) (node (node (lf 113811198697611) (lf 125351842578476) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107957911) (lf 124804636295190) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612375) (lf 1044938479454978096) (lf 140202699612375) (lf 140202699612375)) (lf 3440941)) (node (node (lf 10805780631) (lf 9298122882434240004148) (lf 10805780631) (lf 10805780631)) (node (lf 175925618933792) (lf 1022425980218163268) (lf 175925618933792) (lf 175925618933792)) (lf 811051) (lf 3424615)) (node (node (lf 100617059377319) (lf 963872582355566650) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893214411) (lf 720657306387431444) (lf 13893214411) (lf 13893214411)) (lf 111830139851395718072385586) (lf 1144013269854748679))) (node (node (node (lf 565253) (lf 98963563118636) (lf 565253) (lf 565253)) (node (lf 91882494582086001678942224) (lf 1144034160576036954) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713788998) (lf 7231916398394055458848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114783935)) (node (node (lf 5436219409) (lf 9297996778346138517550) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 127558583386138) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876195) (lf 999917876880801848) (lf 1876195) (lf 1876195)) (lf 3309881)) (node (node (lf 103364831641740) (lf 7600896327959819272246) (lf 103364831641740) (lf 103364831641740)) (node (lf 918844288368394372) (lf 846773496364531724) (lf 918844288368394372) (lf 918844288368394372)) (lf 9224444023323630321834) (lf 3391859)) (node (node (lf 3825541157) (lf 1035930176393625658) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 936853186030469140) (lf 114912724082829) (lf 114912724082829)) (lf 1024117) (lf 963882479503720524))) (node (node (node (lf 1253511) (lf 1035930175722176556) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 9371981942711529554020) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 7305793446681575456800) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 14161191059) (lf 9298185929530488422446) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 999917877820325958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 10805772432) (lf 927841586313281590) (lf 10805772432) (lf 10805772432)) (node (lf 7896134315035445444742) (lf 882783596853805070) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584211047) (lf 3408255)) (node (node (lf 1400875) (lf 8486484170782192386124) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 846773497035620374) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7986667575) (lf 1135024762902249558))) (node (node (node (lf 9597722763) (lf 1135020364117164076) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 1022418280012775438) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066955) (lf 936852087592583204) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 963853893275631750) (lf 837768494254080052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091061) (lf 124809469362224) (lf 16980091061) (lf 16980091061)) (lf 62129454227529) (lf 3277145)) (node (node (lf 125906229436579) (lf 9371972910223507357750) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 936853185627815950) (lf 14027399367) (lf 14027399367)) (lf 1144045712428351662) (lf 981880385338818606)) (node (node (lf 11068532859376786243596) (lf 9372081008709192351820) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125265038) (lf 7674728322658879438870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577667257) (lf 9060614240)))) (node (node (node (node (lf 1335431) (lf 981880382318559276) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 9298140915524447191126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 118760007204890) (lf 14430134467) (lf 14430134467)) (lf 2072701)) (node (node (lf 927837190414786694) (lf 1135033558256893996) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101717107859607) (lf 1022425977131155478) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610177982670) (lf 999907980739133488) (lf 122610177982670) (lf 122610177982670)) (lf 3408175)) (node (node (lf 12416393365) (lf 981883682330198068) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 1044959921273897028) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 3359083)) (node (node (lf 127005875298467) (lf 8412697184591615311930) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 855771900062990356) (lf 13893198019) (lf 13893198019)) (lf 2007219) (lf 918836587625283642))) (node (node (node (lf 1613957) (lf 918834384642424876) (lf 1613957) (lf 1613957)) (node (lf 11879694480) (lf 9298194960918998990938) (lf 11879694480) (lf 11879694480)) (node (lf 122610110882003) (lf 855785095008026656) (lf 122610110882003) (lf 122610110882003)) (lf 140204310257855)) (node (node (lf 14026940559) (lf 918829989012013102) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 1022418281220735008) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 14899724476) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 12617678988) (lf 837769593765707830) (lf 12617678988) (lf 12617678988)) (node (lf 1026932878649892996) (lf 5534689832924518449166) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584194637) (lf 3252619)) (node (node (lf 7046897705) (lf 1144016568390123578) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 882787994900316182) (lf 130305886822541) (lf 130305886822541)) (lf 958517) (lf 112159246516300))) (node (node (node (lf 1253509) (lf 927853678659469356) (lf 1253509) (lf 1253509)) (node (lf 12550824099) (lf 1144040757645934694) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 999907979665391648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 1220629) (lf 1135002771931398190) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1044959919126413348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 108203214782563847118798918) (lf 3408207)) (node (node (lf 11208532131) (lf 963870383332311094) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 6493974567954688507918) (lf 1646665) (lf 1646665)) (lf 8523735143) (lf 3539327)) (node (node (lf 11745452195) (lf 1026932871938179148) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945487) (lf 999895884366217238) (lf 122609573945487) (lf 122609573945487)) (lf 2023607) (lf 1135026961187028997))) (node (node (node (lf 13624270987) (lf 117655261069356) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1022435872199081998) (lf 134702591025301) (lf 134702591025301)) (node (lf 137453652033738) (lf 8560081975002093977638) (lf 137453652033738) (lf 137453652033738)) (lf 3178789)) (node (node (lf 1253401) (lf 8043699249423435006004) (lf 1253401) (lf 1253401)) (node (lf 140200551866543) (lf 1022424879901212728) (lf 140200551866543) (lf 140200551866543)) (lf 15638257833) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 9372080996614564446262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 7674728318260832927758) (lf 14564270277) (lf 14564270277)) (lf 13577312605488510795824) (lf 95666572230702)) (node (node (lf 11142328842871013457934) (lf 981897974907617358) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62127843434573) (lf 8560226081394077073430) (lf 62127843434573) (lf 62127843434573)) (lf 16443580633) (lf 1135032459483644004)))) (node (node (node (node (lf 1597579) (lf 1144009971319816236) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 1026938370301657174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 122059749982234) (lf 981902380672499858) (lf 981902380672499858)) (lf 1139548161054703804)) (node (node (lf 2214731791) (lf 810743596881182766) (lf 2214731791) (lf 2214731791)) (node (lf 100617327796375) (lf 124805575901210) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288977) (lf 104466222612536) (lf 6510288977) (lf 6510288977)) (lf 3309873)) (node (node (lf 14564139161) (lf 98963563479092) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 1044959922079203408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958115) (lf 3375473)) (node (node (lf 8486322021408760414342) (lf 1026922976333529146) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 846773496901402644) (lf 14698504331) (lf 14698504331)) (lf 2056419) (lf 102263641866298))) (node (node (node (lf 581639) (lf 1135007169977434156) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 125351842578528) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 936852087324147744) (lf 135804653084887) (lf 135804653084887)) (lf 3162371)) (node (node (lf 11879587985) (lf 9298122879135705120814) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1022425977802244128) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 122060287737944) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425)) (node (node (lf 2214780943) (lf 8043699250522946633782) (lf 2214780943) (lf 2214780943)) (node (lf 98530627489893313900199942) (lf 999880490666328078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693613) (lf 3375485)) (node (node (lf 15637749927) (lf 9298086866831360507980) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697804) (lf 6493974572352735019030) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980549861) (lf 1135019265344110668))) (node (node (node (lf 1384601) (lf 1026932871938015276) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 1022424876948422668) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 999917875270189088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 12147957909) (lf 819754094670823476) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 1022418282294476848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076870068535266394310) (lf 3211601)) (node (node (lf 12013854883) (lf 9371927874227233570870) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 999887087736193038) (lf 7047028807) (lf 7047028807)) (lf 8523735087) (lf 112159246352428)) (node (node (lf 12550758539) (lf 1144026463994642508) (lf 12550758539) (lf 12550758539)) (node (lf 122609439694991) (lf 8560117995003019984918) (lf 122609439694991) (lf 122609439694991)) (lf 16577781975) (lf 125353251864672))) (node (node (node (lf 9887797105876965343236) (lf 119854284357676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857885867424759956) (lf 1022413882368851988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389402715) (lf 855785096081768496) (lf 8389402715) (lf 8389402715)) (lf 3162407)) (node (node (lf 5972893719) (lf 918833287546896436) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044470) (lf 1044959920468590648) (lf 139650796044470) (lf 139650796044470)) (lf 909421) (lf 3473761)) (node (node (lf 56628540203047) (lf 918836586081779770) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 999913476015652878) (lf 15638143177) (lf 15638143177)) (lf 958563) (lf 918833285130780679)) (node (node (lf 97318524510351) (lf 1026933971449806926) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 104464342319130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1908921) (lf 1135033558256893957)))) (node (node (node (node (lf 7158066364012550996100) (lf 963869282075574316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703087) (lf 1026940568519573594) (lf 7583703087) (lf 7583703087)) (node (lf 565269) (lf 7674584212968361459744) (lf 565269) (lf 565269)) (lf 210015244730486)) (node (node (lf 3288473613) (lf 7896044228741662457902) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 124807723647002) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401054597152) (lf 972881985465417784) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408183)) (node (node (lf 10805747853) (lf 1035926877858742324) (lf 10805747853) (lf 10805747853)) (node (lf 6778626117) (lf 7231763265011608305676) (lf 6778626117) (lf 6778626117)) (lf 1859755) (lf 3482023)) (node (node (lf 3288670247) (lf 1144016568389992506) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 882808890990297108) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 102263641997370))) (node (node (node (lf 1630343) (lf 963872580610506796) (lf 1630343) (lf 1630343)) (node (lf 3959840787) (lf 1135033558256894048) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 936853186835775520) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 1543675923) (lf 9371927869829187059758) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1022408385884373028) (lf 12416639129) (lf 12416639129)) (node (lf 128108474179749) (lf 1044949475510779984) (lf 128108474179749) (lf 128108474179749)) (lf 3506497)) (node (node (lf 270361) (lf 9298077847537477845046) (lf 270361) (lf 270361)) (node (lf 118211393151171) (lf 7674521152677973508110) (lf 118211393151171) (lf 118211393151171)) (lf 15906676941) (lf 3473789)) (node (node (lf 12416589993) (lf 9298122895628379537484) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 999887088273063958) (lf 44535523139599) (lf 44535523139599)) (lf 8523800679) (lf 113258758275150))) (node (node (node (lf 1006739467) (lf 1144026463994478636) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1022399588314824718) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 855780697229885476) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 84023517546404981246148614) (lf 7600896326860307644468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 1022424879364341808) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1908841) (lf 3408215)) (node (node (lf 55528894341157) (lf 1135007169977778230) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 999895883829346318) (lf 5973352521) (lf 5973352521)) (lf 16040911023) (lf 9060614188)) (node (node (lf 11068532859376786292772) (lf 1035940071998275660) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 936853186164686870) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023641) (lf 126450683084807))) (node (node (node (lf 1171471) (lf 126450683084844) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1022431474555158548) (lf 31339772698647) (lf 31339772698647)) (node (lf 1024097) (lf 891816092124102704) (lf 1024097) (lf 1024097)) (lf 3309863)) (node (node (lf 3825475609) (lf 927840486801653812) (lf 3825475609) (lf 3825475609)) (node (lf 21475295280) (lf 127558584074344) (lf 21475295280) (lf 21475295280)) (lf 892971) (lf 3391845)) (node (node (lf 88859811120685952419553286) (lf 8412643141396086767674) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214723) (lf 675621309711040532) (lf 5302214723) (lf 5302214723)) (lf 974931) (lf 98965106982964)) (node (node (lf 131404458762415) (lf 1144027563506270286) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912791199888) (lf 103365904564250) (lf 114912791199888) (lf 114912791199888)) (lf 1024123) (lf 139646433361925))))) (node (node (node (node (node (lf 1204357) (lf 918829986595848236) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 1144027563506401358) (lf 131403384938639) (lf 131403384938639)) (node (lf 745555) (lf 12752224282) (lf 745555) (lf 745555)) (lf 2089211)) (node (node (lf 783705509597364358) (lf 1135032458745249836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091751) (lf 1022405086409916438) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612367) (lf 936853187909517360) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)) (node (node (lf 12416393367) (lf 9371909858729212428340) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1022431477776384068) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 3457383)) (node (node (lf 127005338443943) (lf 9298122885732774887482) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 792714901499101204) (lf 13758980291) (lf 13758980291)) (lf 2023669) (lf 1035927976698888197))) (node (node (node (lf 1155205) (lf 1135006070465789996) (lf 1155205) (lf 1155205)) (node (lf 97318457376912) (lf 1026940569324912730) (lf 97318457376912) (lf 97318457376912)) (node (lf 12618104419557713788950) (lf 7674638256163890004000) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114718431)) (node (node (lf 9731956877) (lf 9371783754641110941742) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 1022407286104293408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892579) (lf 107764891746372) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 10738630796) (lf 8043618185729653817398) (lf 10738630796) (lf 10738630796)) (node (lf 8412634141899923931268) (lf 7674638245168773726220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 3424627)) (node (node (lf 7046766629) (lf 9298194943326812946490) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 972881983049498644) (lf 112713566560397) (lf 112713566560397)) (lf 8389566517) (lf 981896878013235276))) (node (node (node (lf 1384583) (lf 102262098051116) (lf 1384583) (lf 1384583)) (node (lf 12550856883) (lf 1135032458745348196) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 7674728328156437577760) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 12013723795) (lf 9371972905825460846638) (lf 12013723795) (lf 12013723795)) (node (lf 1414197357163462698) (lf 1022425978070679588) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1892455) (lf 999917878491414608) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 2617548835) (lf 9298086854736732602422) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 936826793187557390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523751535) (lf 3441023)) (node (node (lf 3154485291) (lf 981896876469731404) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300559) (lf 855780696290361366) (lf 114912858300559) (lf 114912858300559)) (lf 2089207) (lf 119855827910746))) (node (node (node (lf 11476770955) (lf 981902372551442476) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 1022424877082640398) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126021967331868874) (lf 936853187104210980) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359007)) (node (node (lf 7896026202252887867526) (lf 9297996781644673400884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138551150198964) (lf 1044959919931719728) (lf 138551150198964) (lf 138551150198964)) (lf 62129454227497) (lf 3359067)) (node (node (lf 125906229469349) (lf 9371981917422762115126) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 972881982646845454) (lf 14564270279) (lf 14564270279)) (lf 62129454063665) (lf 95666572099630)) (node (node (lf 1433647) (lf 963883576398102606) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 999907978994302998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007273) (lf 138546787385351)))) (node (node (node (node (lf 1597575) (lf 95663954444332) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 117655261151318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 14899724314) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268)) (node (node (lf 927837190347636870) (lf 1144040757645852716) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669463) (lf 124809469149206) (lf 135802102669463) (lf 135802102669463)) (node (lf 139652943790294) (lf 7969930285327948841008) (lf 139652943790294) (lf 139652943790294)) (lf 3457327)) (node (node (lf 14563877013) (lf 9298140896832749518900) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 1022431477910601798) (lf 13624729795) (lf 13624729795)) (lf 2056429) (lf 3391851)) (node (node (lf 127005875364007) (lf 981886980865081402) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 7674566191972782178324) (lf 14698537163) (lf 14698537163)) (lf 2023651) (lf 927843786880041018))) (node (node (node (lf 122887) (lf 100062001020972) (lf 122887) (lf 122887)) (node (lf 97318457376912) (lf 9371981937213971415130) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441748167) (lf 7674674284960909033504) (lf 119311441748167) (lf 119311441748167)) (lf 9408965512754617893054)) (node (node (lf 10805715085) (lf 9298077843139431333934) (lf 10805715085) (lf 10805715085)) (node (lf 3825655849) (lf 124807187529760) (lf 3825655849) (lf 3825655849)) (node (lf 57731139018789) (lf 127556101046376) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 103364831641740) (lf 9297996782744185028662) (lf 103364831641740) (lf 103364831641740)) (node (lf 1630279) (lf 666610811921399822) (lf 1630279) (lf 1630279)) (lf 7584194605) (lf 3449251)) (node (node (lf 11342766245) (lf 927853679867445324) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 936831191234068502) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2072821) (lf 1026932871938015239))) (node (node (node (lf 1253521) (lf 963882476215304236) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 1144052852273938544) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 7969930276531855818784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 3556974613) (lf 1144009971320356910) (lf 3556974613) (lf 3556974613)) (node (lf 105016045559987) (lf 1022424878693253158) (lf 105016045559987) (lf 105016045559987)) (lf 108203214782563297027211302) (lf 3440975)) (node (node (lf 11476967587) (lf 981884780768084022) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 855771899660337166) (lf 4899528773) (lf 4899528773)) (lf 7449927759) (lf 126452897726469)) (node (node (lf 12550791339) (lf 1035940071327137868) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 855785094336938006) (lf 131405666967695) (lf 131405666967695)) (lf 17114783975) (lf 1135026961187028999))) (node (node (node (lf 909820592747806859) (lf 1135024762163740716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915996881045) (lf 1044959917650018318) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331868874) (lf 8560118003799113007142) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195173)) (node (node (lf 1677910037) (lf 918833286473154612) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833775) (lf 1022431476971077688) (lf 140200551833775) (lf 140200551833775)) (lf 15638241481) (lf 3318163)) (node (node (lf 1026919682161262724) (lf 7600977394952135344186) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 7674737325460087685134) (lf 15638012101) (lf 15638012101)) (lf 13577312605488242360368) (lf 1135002772669693998)) (node (node (lf 11142328842871013425166) (lf 8412697195586731589710) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62128917192783) (lf 999917874599100438) (lf 62128917192783) (lf 62128917192783)) (lf 16443580601) (lf 126451354222597)))) (node (node (node (node (lf 1335443) (lf 819754091852234796) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1035945569556414550) (lf 1450033) (lf 1450033)) (node (lf 729157) (lf 1044949469739221018) (lf 729157) (lf 729157)) (lf 2089087)) (node (node (lf 3288473615) (lf 810743597954924590) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 124806381305882) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 936852088934760504) (lf 6510288929) (lf 6510288929)) (lf 3375413)) (node (node (lf 6107389979) (lf 1135006070466150452) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 124809469689944) (lf 1613893) (lf 1613893)) (lf 1958091) (lf 3408241)) (node (node (lf 8486322024707362447494) (lf 1035930175722487866) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 855780696156143636) (lf 1679437) (lf 1679437)) (lf 2056403) (lf 1026922978682372154))) (node (node (node (lf 1171591) (lf 1144014369366392876) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 1135032458745249888) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 972880884343177248) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 14027071633) (lf 981880382721572910) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974297) (lf 1022431475360464928) (lf 101717107974297) (lf 101717107974297)) (node (lf 130307766132933) (lf 972885284402954308) (lf 130307766132933) (lf 130307766132933)) (lf 3408193)) (node (node (lf 1812127759) (lf 918834385984782390) (lf 1812127759) (lf 1812127759)) (node (lf 98531217821732469624815622) (lf 6493929531958414721038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389500973) (lf 3391869)) (node (node (lf 11879653541) (lf 9371873843126332932172) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 855771900197208086) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980549813) (lf 1144026464598868044))) (node (node (node (lf 1646745) (lf 1035940071326973996) (lf 1646745) (lf 1646745)) (node (lf 64325255864357) (lf 1022425976460066828) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1044957170078908448) (lf 1777753) (lf 1777753)) (lf 3260685)) (node (node (lf 810731505810817156) (lf 819754095744565300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004373065261234) (lf 124807187660848) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9076870068535266394278) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 1026920777310273590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 7674593210272011567118) (lf 5436416069) (lf 5436416069)) (lf 7449731119) (lf 113258757996588)) (node (node (lf 837765199679471754) (lf 1026932872743518284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609439662223) (lf 104466222333974) (lf 122609439662223) (lf 122609439662223)) (lf 16577781943) (lf 125351037239303))) (node (node (node (lf 9887797121270329483268) (lf 1135026961187029036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002839869819446395028) (lf 1022418280415428628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745549) (lf 8560118009296671146032) (lf 745549) (lf 745549)) (lf 3211559)) (node (node (lf 2214797333) (lf 9371864822732938641460) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044462) (lf 15235268796) (lf 139650796044462) (lf 139650796044462)) (lf 893027) (lf 3490145)) (node (node (lf 88858040197222780681601030) (lf 9298077849736501100602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 8560226076996030562318) (lf 1663051) (lf 1663051)) (lf 958547) (lf 918833289090400308)) (node (node (lf 105015240155303) (lf 1035941170838765646) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 882793492458504218) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1777849) (lf 1135033558995271782)))) (node (node (node (node (lf 106501) (lf 981883680853491756) (lf 106501) (lf 106501)) (node (lf 3288703017) (lf 1035947767908532314) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 7674593220167616217120) (lf 1761367) (lf 1761367)) (lf 210015244730478)) (node (node (lf 5435957261) (lf 8043618181331607306286) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 124808529051674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827491) (lf 999907981276004408) (lf 827491) (lf 827491)) (lf 3424567)) (node (node (lf 12684894357) (lf 9371981916323250487348) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 7231799293808627335180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056395) (lf 3506545)) (node (node (lf 3825541159) (lf 1026922977138868282) (lf 3825541159) (lf 3825541159)) (node (lf 5436448781) (lf 936852086518841364) (lf 5436448781) (lf 5436448781)) (lf 9224480056518695862450) (lf 1135009369739460666))) (node (node (node (lf 598033) (lf 981886979388424236) (lf 598033) (lf 598033)) (node (lf 12282405043) (lf 1144040757645852768) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 972881983854805024) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 1812111379) (lf 95665028595758) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 1022413883442593828) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229124) (lf 127558248546408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881)) (node (node (lf 270353) (lf 9371864823832450269238) (lf 270353) (lf 270353)) (node (lf 127007486173379) (lf 999881590177972238) (lf 127007486173379) (lf 127007486173379)) (lf 16980484301) (lf 3539325)) (node (node (lf 15637815465) (lf 9371909871923351961676) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 855774099220496406) (lf 44535523106831) (lf 44535523106831)) (lf 8523800663) (lf 1135020364855738446))) (node (node (node (lf 1812045835) (lf 981897974504865836) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 124804099424270) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 8560081973902582349860) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 118209782161559) (lf 8043618184630142189620) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 1022425978875985968) (lf 12685107381) (lf 12685107381)) (lf 62129454243941) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 1144014369366736950) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 999900281875922958) (lf 7047094345) (lf 7047094345)) (lf 17114718415) (lf 138547525812268)) (node (node (lf 90673421184014633310388236) (lf 9371981929517390020684) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8191291231262545068174) (lf 972881983183716374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023609) (lf 126452897726560))) (node (node (node (lf 5301985295) (lf 7516979244) (lf 5301985295) (lf 5301985295)) (node (lf 11437512781245968695318) (lf 1022435872601735188) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389402701) (lf 936852088397889584) (lf 8389402701) (lf 8389402701)) (lf 3326247)) (node (node (lf 5972959257) (lf 9298086853637220974644) (lf 5972959257) (lf 5972959257)) (node (lf 21475295264) (lf 124807724646468) (lf 21475295264) (lf 21475295264)) (lf 909411) (lf 3424613)) (node (node (lf 88859811120685952352403462) (lf 927843785336537146) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 5903633724897170210836) (lf 6107553867) (lf 6107553867)) (lf 974899) (lf 1035926877187244037)) (node (node (lf 131403519221903) (lf 9298185947122674466894) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791167120) (lf 104465416192026) (lf 114912791167120) (lf 114912791167120)) (lf 1040507) (lf 139646433361927))))))
set_option maxRecDepth 524288 in
private def p22417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7266ac51d0a3601bc6a646d398d631cc13e8bc48c4317fc2a983c30c4233543694dd3815a0f1c6e8c06d0111373e01b803b041d373629a815d03b915462a885bd0c41372e1bc83eb07850af615e80df054930ee06f8c3a9b930e141f14c3b88be11325fbcc3b169e0efc61e4bb9807200ec15446a796a22ee409b8bf68c87190c3534dc78b4614c4307c5fd0c1d371634d86878e3a1a1a6e1ca79158609545744ceb99ba0bfa657c1cb19d5329e6538cae8da31c743684ca7895e329a6e0c14105fd36fe39f86bf05f936f6217859e84a309442cf4dbb8c06072c16347018e021c7434d4db99a521ab267accf50b091a2e3a1868a9b5f066c5694077808236bc03b4db787fa1ad26dac71d0e0119263968649008136ce2d18531093e09dc0ac84b30c1e1bfc397873a9b6307dc0c946618e6219826d2c1111b491c9639c87250b0936be32986469b5b12044e049c9939211c423b89d29393288c23d89c891b308dc11c88d89b5709fc3a3869f8e5e1a7a6d4c5ab0e4f1cbc39385849b4f0bd410644cd839234e2212c5c3084a1a3c26647338daa194e39986529b4b02d402d4da3816e016a3eac7d50fb2016a337c04102c219bc32346718e5a19c26d0c0ad00b5367e66e82fc9b3b045402d4d9b83920b2a213c0f30202109a6c7c2cb1b1e118a6ccc40b06220d126cbc6090abe0e3c317859108cd365605b81451b27015c1ff4d91849e09346a94d8f8d621b043764d8d8c06335a6c5ccc91b1302d40a246df8e5e1b7a6c3c6f90da5361636086b08e0f1c74383461b8bfe186c2bf82c69b070ff439a4d398c0634e26c0c0b9080201641184d518c160bb42b08525072a0e4c6a882dc8d971d0c3654d3b894234ea6bfc0ab011135461268d509afb146c2cc846c9af70ccc2664d7989be15aa6bbc219060135d61c283ae9ae70dbc02d4cd18c161c4416d87f3049a093c6aa464b8c960102388c60b0a46074c0ea8cd08d4b1bbc35246438c861a02284c7110a1135c62fe85bf0c391cde30584690b3a0b7231dc63b0e6d35be1f6856c9adb354c2924d6b8c16073c17685610c5e164c16e4d698d6a0c02373c7430dcd187e2ff861e9acf0d0c6664d658aa6187a6b1c3010def1cdc39c86b68c7f18fc37b4d618a8e33e2116c459084d08a611680510451114e38a856c8303060410a444d88a616442264d5f87220e3400e454d8bfe16f42a6861a899f12842674d5d894e156c1a185d509b5356e0da81af0981356625384ab03251c36321870d0a111bae31f86ea9a87182c6a14d578e721ba26aac395072600726a9c38b070e00726a8c24f0039353e111856a9a9b12a4255801c9a9716fc30c4d4987d20f8a6a3c7370e721c5a6a2ccdb0e29350e17186149a83151c30c4d3f844615b2695c4a50b6a14ec2604741839e0842349cd2b0e81190632086928c7b17fc31e47058e5e1c1269ec1c7043607aa387c70f0a1134ee19984ce8d1f1c1c38e86e08c7b071c31087490c7a1a3c10c81ea9a7308e41634d378a0e0f0a69ac10901c534ce20284248c3317fc30c4d31984634be5e3813117fd34b60e5821d03d534ae3a187349a531c743474d27811e0234008804f01c934960c8855d0329348e06080d69a4300ec0c8855d19f51a8e02086a30c971c4c3254d1f8496167c06482a29a3b0c241a34d1b805606bc0a6816c9a330a241614d17881611a2061c0c50186167a68ac24105a9344e07185d901c9344611f82a2999b175c6664435885a10d42cf4d0f8052043402d4d0d829a05aa685c5b304e9342625284a9064d0f4629e84f2861f0f4418783449a0f054c0eb4d058ab6110e1c28524887b110c21e859e9a070d941e483fe9a0300f41b4805a99ff0b0c2d982788cdf1ccc3374cfb835e33ea67ec111028933ee01d814d03291b1639886c499f317fc2e0862099ef1cd432186a70e460b1c282858489ef13dc27e8585058e33d6393872f0d5533a6027846099cb0cbc66cc40508b21092667c56307cd0ff63a186a687f70fec02983fc88df333c2374a4d893e16ac29a8ce894570ab417f44bf894a12fa4eec5d90b3d2326304838908d9222e3048ce48fe3181429f83890c2a162c23646a98d5211f452585af0c0a185452686a90fe228ac23e8a4b0a7e11cc4ee47f188fa292c2d786050bfe1854285850d0a221fc444588c90282336410c8cf38e9a0c0435fc6410d7d33c666d86f099db0c8400e4a038c1233b248ec5a70a6e183a16bc60b05ad0b6630582d88d53293448e86050c12182c5258a2b134a045c354491d949a24744d282e31405247648e8a0388fa292a354c5ff1406190c39a8ce70d5218ec3a2861d0c3e15cc27a860e99cf0b242bc8ce699df1d1450bc7390d51280e2ff86a70e820b242bf861c923b17fc48e86a90d5e18ec31f87450dd617fc30e861f0afa16fc2808553142e280c678846319dd33c608b8cef945633b6205838f08d92476172888b123a0724675c237058d33a60ae84b499cf0b2c27e860e99cb0e3c205846e8e1f1ce43874ce386120d8c2d8832899c3180408b82ca99bf08642aa82fd0c36337635a8cdb8e861d0266cc5550c3d335e2e0861c99ab18fc3a547f388da167416d47f194761fcc3f8847b13ba181429f8cd38a4a07340e88cd188da333e208841300393336253855d031e136a665c5d30c5d332602780550461) (ReplayFast.packedGroup 6 0xff430d4e8d8d6e1ad450b8cdb0c353a2e2cd858f05493a263018e851d0f142435687490c353a162bd85811d07186467782c69d0306e40b54e7f8b9a0a826b9c02d1ae539f6032807a9cf711f423c8a1e9cf3102c2274e77882a167a73accf50e5115fe2bf82c69ce706740be4e7186ba2c52737c28901d139b629b8e6b8b4a183a734c1cb03d9399e0328086995f0d8c657415f828e057a732c5b51cc70ca41d7422783f602ac1134e61820a03a272fc0a9011939762ad818d09b5396e2aa8618969f04dc5a74e59848e0a8a72bc2ab05fd38b60e78e2c9cab013c117431186221052729c915146a057443f4e5181b6171413f4e4f848e0ba47244e4d8b7e1872363c6c70de109fe156823504fd392e0e38e169c93073c16e4e3b857238ea4bfc97f07d625d2723c51905b93916123859e9c87156c2ea834309a939060ae85ab096538fe28382cc9c7b155430f4e3b847e342a71cc5e709a938de12481929c6b08fc15c82729c67057412c4e318a6214dc4424e2f8ac20bb43174dff85be09046ff8e1a9c5b0b7c68a4e2b91ea0fac47e4e1b85be386a714c2411bae3452713cdd705b537ee2ad8dfa9c4b16e425f4e238b62356a710c5c909b5387e2a98cf89c3b040c0714e1b84820b5a66bc55719ad386626e84d69c2f01fc2ab81ec9c2b04c45ef4e1380fe155c6e54e1181b61714116c4050459383e11c82c89c1b0424074495189ba1302419c95b106611ec49d483390662544705c38908d5382628384629c0f013c2004e05848209d2700cbef026a2de24a6c10501c525162058466925b14f419448339066256c2d7847d12d1235e2b18524906725444ad8e0112d211ec49d853f0c2a0b8c172892d1066235c0e48237058e36143a6863112d618746b285bf128a120c4a64e038482167a700c47d12b537fe16d81cf05f125464a8847112b537f6035808e9ab717246ad4dfb86860f726fcc30d064937de29b860e9bdf137419784d49ab713a426a84d90a1615746ad8def03211a4e349860e9beb157426a4df382a205a26f8c169098537be0a684c09bdb08dc3078d83059137ae2ac85cf06ce0dd426a4de9836a06426f3c2e305e90c8e29e8323097d37862ff82370c321c943a24d518a7635426d9c10701c536c616f82da9b4b06f41614d9b8c8e19d40bb4d8f8422084c0e6819485ab073c16a4ce7846e0b22299c53319cd35ee00a80869aa316d425f4d3d815a0232693c1bf09e53466226844b081e038a673c31d0961337e055808c99af071c28443df8a2e0f7a657c309069101de00f80768fe717f46d94743839e354239cc6031b1d13e601b8de0884b1284212446f8c1211ba27bc4f909ed1cc62fe8ce68e5f17fc66f472d8b8635ea31ec5550c791cae30587f28aa317fc2a842bd8b960af2394c603195d1c8e01d8db08e3b06f46d2471b8c06366a389c1071a311bfe2a58d3c8dfb00e46934181839a060237cc5ff19ad1bbe05882308597180c16544b1893e12c2068c02101a10586011816082c7008c0b1415f8046057a18fc025063d01ce00f807280eb007c03a40dd80620372040c02f010105e6019817882f700cc0bd4177806605da0bfc03302fd05f6019817c866f00d419b4335806a0cd219cc035067118762ff861c8d071ce434146db8e721bf2326c7430c99052e3a1814a8d8f1d0c36d46678e86199a33dc7130cf519ce38986728caf1c4c32b46c38e261b1a31bc72d0c6d1b0639686c28cf31cb433c46898d821a22371c6f90dc519a637c86688a131c7428446d98e3a1c6a34cc72f0d311b2639786fe8d671acc36c46958d661b2233ec6ef0d2919d6377867c8c6b1cc431a466b8e6219d22c2c72b0b09193e39485848c9b1c8c2c2414b8cd6052a020c64f0081191e32680408c8b191c02046398c8a0102002c639000918de31b80048d631ac43608de58e9a1862374c1170592160c2ff82cb0a0e15fc28186190e8a1ce437484629acb17fc6b242c78c060b1a164c60305910b3630182cc88c7180423144b3893e12ca25ac49f0969374601b8dd09a6b00e469a4d7f806e35fa6ccc03d1b31365e2438d969a2700e46894d21835e3482692c03b1a49356e2528d5a9a4700a46914d1d807a34726f1c5531a95345e3048d169a2b182c68a430f807a0c3a686c1af1a19064601d8190832700ec0c94195807606521a4c03d06910d1e01e8346868b00f41a2434b807a0d2a317c6070c5d332e3038cca832f00ec0cb416b805605aa235c60908d511a6304846885bb182c16e44678c12119a236c60908d9055e2558156862b12a418a408b806e022a047c037011d136e25384da81cb00e407240e78072039a075c03901d503a601c80e8811b00dc0464087806e021a044c037011101ee013807a81af00a406b40e38072038a260c4a50981130e25284c289b3129c26c44d7894e135a26ac4a709a905a6015816882e300ac0b8416d805605b20b7c02b02dd0c9e0168326864b00b4192432b805a0caa194c02d06510cb6016832c85ab182c16a42db8c160b6a48ec5fd1239131625284c48c2b181430a4dd3806e374a6bec6091af9356601d8d589a1300b46844ce3805a338a31ac63500093786043806b1bbf01b42924ddd9bba087411188129bbb233410c88909bb70d2425483110b3d37662cf80cb19a9375e28e81d503a6167c6eac40d081e)) (q (ReplayFast.packedGroup 6 0xa3c5e28199003209ac1a280831f4304dc5ac4f9d897a066400b801915ae2b642f185ef0bf23e740618c8118d62e540cd8c5b01023e7e20d8c7a9f2317d47c84f9d89a606527c8c2c10332005c64281a702d2316a25ec4bd18b6066c7c84f9b98f63e4e1b78328897b173425e8f929f330f5c0444f93990a06847c8cc6b050e31e225ec2b915ae2b641388b950332005c0b684bd097712ec63d4cff8262308225dc5f9053b106c640428f83322b5c56c84bb053a31cc146828f18d606840cd8c851f22316a14ec4bb1f262b5c56c819f034a06b46358c5b190a0a747cc44bb833212ec639810719fe0b0a6d1c00b000e0dac6d144bb834a316c0d68c8515ae2b640cc8017033e31ac0ca84d11d8616cc25d4f9989763b0a7cbc5f11d853e4e0608cff018e342a67fcf99190a3e4c0cc8ad715b233fc14685d718d63e440cd8c5a99ff3e4c0648ad715b233fc635819b1f2e316a67fc1071f3232147c980c1018e066456b8ad909a23e4467f4f999f26032456b8ad9034e06b462d8c731f2f172412e4f938332005c7c98c85034206b46358f5518e53e4e56b8ad91f2616cc7614f9581122d627c9c0c1018e161c2f182749f23032400b8ec304ba3a4a7c7c19518d53e36184836306493e2e1b684609f1304745928bfd013e0e7c7c3c05f00e93e162e884891ec53e0e1a883349f03044c05481449eff04745924f7d83660b0a7bdcec301c93de6149829b0b3d3dde1b3834485170304072428185160a042cf4f75833e066c639826918b53a8e01a8ea284d7001c005805a84bb09ac12e859e9ee73b0c7af4f7186160c9a12fc0d704be09b42cf4caf861232bc1a28f6f8ab6135a033c06700d214927b6c371021210dc230408186de02027b5c1af1e353da6028805900f600541924f67804e02bc02d43c7878e0f3c2924f6586e210027b1c55f0c5d3d861ef838507ba3abc2b18e669b5b12247174d938392186a4e4c5c1055a367c30c43d9861a0caa1e9c3d3139211f46d643d388f227220ffc3d307b214920fac1f503fe149268dc0bf04aa03420f2c04f1b25076e0ed84fd03c912ee25d8d1a9ebf042421b80e49ebb10fc06480e49eb70f5c1a24ce980a633a2574cad705f62ba27acc03900763a2a535c09514d53d5e2b38ab69e93032c6a64daf9e922c341ab8b14957b2af46d78acc9eab0a340ca4f53814e399a7a8c09b1e9f017c0394f4d863a2be255ec1a703422af27a5c02500462b127a4c35f06b62c1a03bc39d00ed3d1e010802514f53cc61348f309e730d9c79c4f4586a21912798c4a509563cc27a1c3fd0d2d3d062578ab2951b00d40188a8c889f163c2cc84a70952114422783c9068d3cde79f8f3715713cfe24c849716213cf61e68e8e9e77129425483289e73129c254843306913cde24a8ab695072b34541825515e91f8e1b580b3075210023eecaf505f62b9a3ebc4a5094e1f5c3ee84df0fc53cd60ca820c9e67064c1524f31837205b2797caad154e09545394f2d894a129c795c05700aa13ca794c6ed1b0a0b22793c0b907fd3c962da86149e4713346db83009e430c241944f1f871e0f8a224c4410892167a78ec1b303290a56689829501c5348e0818d229e3705340b44f1982da346c0dd84d69bd3136c6f484d49e2f13140dd84be91530fcc1f788a89c73172471c859e9e2b02c405c83b29e27177c2f5859e9e230bac6654f0f8712119a786c1b902e13c2e2e682a28d271a4c30c472d89421cb2784c10501c93c1e2ce871105b93c166fb8d471a9d05860d381609e0712143174f01820e03a2722c5cd1c8934162538d049dff0c5c2584e458c16391277ec19305413bee26f8ef98a8a353a77bc0db17ad3bd630c8503058d3bce11181dc9a9f14bc6a74ef18a8e3a22777c4e90bf53bb619984249dd736dc17e4ee98c0e174c773c23f0b3d3b9611182fc9dc707241634ee1829a064276fc317076d3b762c982728db71b6c38b4edb82263b6605b81449daf1a243904ed58a7a0ebc1db84bf016613c4277805a9da7137c2584ed18b2217ea767c5cd05723442766cd450c313b2e08784609d93102c4644e298c1638a2763c6a914753b16762847108fa21da762c87108f222022f6c3fb080202b41f345e18bda17842cf4ec38192031c2cf466d8cda18e2710ce2109e50ee61dc851107613b06121824905853afe12681d305b519fe2658179067219f634a867e88870ca4192853d088519b6335817703ce021a323c5130a460ed21f2c5b909890f461b484d307a2110c1a343df87be0f92271c5590c5d0896323867d044905860198023028e138c0bc866b0cda18e427281609d2b3a543364ebd8172100275dc0b307fd3ae602c805508c13ade15384009cab015472a4001800205da75ac11302893ace0de822e9d630da41a54dc98abe3722757c50b0a2e0ed2756ccc902893aae02b81448cdf0ff435a82fe89c7008c27184df0cdd3aa602c805107fd3a9e05a822f1d4b01540a24ea386aa1922750c52b1d3f169c3074e7f847e39fa74ec5d70aba063c26b4e9b8db21aea74cc5b70c290a9e1d283ab0a490a7e1538593053d3a5e07d80bd0846037225bc4b706513a5633581789cfb029c73e42718376005c06182711d2712ec0b64e918b621302142c28f050a167a14ac2950b3d020625e832880bb01740404e8f80ca029c044461b99b6) (q (ReplayFast.packedGroup 6 0x383e6668e9d1c070da41a24d79843a35e26edc555043a33ce679861e9baf08dc7714dbf81663ada6d6c5b11da90f460da83d09b47182c713425f821a097a6cec4a71c71356e29f8e649a8f182c6eb4d1b807a376a358c5c10d6117be29585ee842714ac10944ff89fe3a12271c5d109c51a560158694995f03e468d44a386c632ba0a5c4a3029534f61e68d3c9a430b9474c4d1d82060a2a686c5d11b59057e0cd815e99ff0ae473f472d8a9e1cb2678c5d71cb90176049805c998b06dc0b54c7f820e39ba63dc52b1c611c8e0d8872298e706f43774c6b835e3b8262dc3631e4130861b68f3a97fb05346904bc586c634725cac02b1a191ac63588d3896bf04d45af4b79843a36fc7504673848a19ca5acc5d709b50f160f885070789138e2ac84e3088a136a592c1bd1b392b660db823081030c94040832895af175426c492d806203d432446d382d238940b546c380a608c2103c1d1040e377a360c56307c11a566868f6b0b720c8a33fc5cb08a900fe059803e8cf706fc115467384860072332c60b1c0517c612182451abd17be1118df71a8e15b2109c21d0ad5082e1098519041507b62a581ec8bcb12842a2870c8bc713a474e44d18a763c92263c5130c2912f63a6861e89771d1450b8e0e896b11ac236840b0925109649683b487630ec41da853d1e410ea66da84b485ab091c16a43758a523b4a19ccd4119e2127218fc40b090a119a14ecb79198e0efc662429b8666137c21242719a263d742cf425d820e0a24071400395ae2b640018bc504ba09e4640426d8ca63e1a12ec003178a0304268403f875201ea003c089010e0eec0f3867e8007000c20f800700b2015401f8461190107061a28f6f069100fe5fe80031906108c63e8019000e016420f8f5b1f41000e0018bfd026e00fc2f18b58821701540288144800731fc00180ef01e603d45ca8c7319022b6456b84ba810314f4260400397fa000c01fc00700a2004409b8f9480070eec0018c7b17fa001c02880590022006456b8ad9026e2d646418c79010e0f6c19c400380062ff4018808101760094085866504e20372001c003172a0a6c610809f1efd000e001800700a2004414e4003804200c4003808100320c7c33980030216192c63d835f190a06d40dd81c118d6316c639814704aa058c2568f9280072ff418f86c30cf60eec04c8b59007e001c0288081002209b40438c7918fa079c102825d1f0631ac0018176863f001c02880590022006456b8ad90cca0c7c04c8b59010e158c20e8c7b18f20ce61018442863f02ec06e83bb00422ff4138c031000e01440408011026e09b45ac8c7d010e0d44263825d81b20ce425e8c6b0da6132c0e08c84821700941ab864a800f001c0608bfd178a042c67f416d86ce016a085c007021605b41358bfd01822f140548fa082db097463f8007002e0d341388c8106ea0d9c1b68c8518fa31ec18380d3023a3e245928655073e1b040b6831e897717942f880c284e3014c00380c1178a2ff4008827118fa09b609b826c84e3001c0608bc501ea0d34029825d18fe2ff405d8011002e108c1388c7b06de32142f786c50cc2037409b827b16b212ec04483bb067109c60608bc508460d340298011060e17bc3628271066917be3288f8884bb001c085825d1b46320420b8c7a8bc70f3464143cb86ca0f2c1a245e18c961b9422d4007800e3204268c4191729131e34a8040897b081463c429d853a3e5225dc4c709963e3a14cc39700e905b625684af02da316a147c0ad051d001e0038c2105322f1414dc13117f90a6656b8ad9021231e4641843701d20a6c2f48ec284f317a42ee8ec2800f2e540058007022609e45e2829900b602a45ac829d826e2ff214cc36d083a31ea13cc11304f231f41b3843908c109e65fe8279190a044c14c8b950042020400580070032107463d836d1ece016c592809100be3a8c32a8075072e0c9214ccb9501de03ec07c8bc519020a64639425d86e2097214ccad715b217947cb428f8796022213ccb950be61064640427187760efc7ca426d96b23e64641425d822602dc135408184ba31cc0d68c85034a316c0cf8c6b0332005c56b8ad9010209c42688195053231e2040c25d18e606b464281a518b6067c6358199002e006456b8ad9172a020463d826d1d2609e40ca819304960a742f0825d18e6067c635828f178a2b5c56c85911a3e2ff41028fa084f3097463981a518b606b46428017033209b4274816c84db09741228d0a84bb00642f1824504ba09b45ca85ef04f2020425d426d84ba178c12284bd0332005c56b8ad9018a09b47ba859f18d613440ca425d990a005c25e825d1f2206640d08c6b0b9206522f1c25d097a066400b85ef0bc632140d381a118b631ac0b68d5b0329178e2f7825d097a066400b801915ae2b642fc8c811f363e740ca8c6b0336316c0408c7b0bc6106c5ca45e38bc6030a7cec4bd1ab53e6e0cc801700322b5c56c816d18b6066c635819509a2030c5ca841b1f3517be12e84bd002e161c2f78f91833232140d08c6b032a349426a425d8332005c7ce8c85034e316c12e85b10b6605b212ec199097a005c7ce8c85034231ac0ca85c9034e316c56b8ad9018605a45ca8199097a005c7ce8c85034231ac0ca85c90322069c62d8f9115ae2b6412e840f17fa3e7c2fb8c809f3f3e8c1b18f9e9f47) (ReplayFast.packedGroup 6 0x390629a8e408e570b8c16d858d20b21caa336c0330cd9001e0d08006a00f173c803505f87d20ed282ecc6b1f0510a601a80310851416e32182c6a0b3144430a50578db241562a483ef0ad1414e2a28568a0a3361c3484d6f8a5a35ba822c141093917562ea9044a09f0c241934e3f942e355c71f504d87de15b2825c3f30a5a15b2824c5470ad1411e296885a9c7f38fc2314e958a2e0eda4d8c3ef07e626c2475c3f311d533be06d8a0c8dd30e441f1457d8dd233bc2be4163828e3a540b1504586861152821c55311f904be134812ea0830cbc1e045b980f20e2c1da402b8b7200aa81fc1c70436077a7e8c2411fa140f606380eaa07714b410d839903bd0c5619e83149c53101c2028a088dc33b0c07544cf899e1b826c1c1c91cda360c16345b78b6e0b8471450398a8e352a81bcb95054940d60ae8e410e02096a819c53f0c293d0e11b81c902ba0b347a1825aa063006400b8ed49d0715540e58e82a05f14bc2968852a05b148c10846fb87fa1bea77acef50a2e0c7a815ca171bad06260c482a09cbb167472e8fb886430c8418a5029872a119a6bfc1891afd409e1da89ae82cf16e40b38276a04b14a4284502381520222810c9d313f60fb4520501da03a23ba80fc4851f493ee61248fb8a03b24541f688faa03717442cf50179b261a02174c539202d00ae01582e884c309842cf5019942e160438750178aa60de4744501583ae14924f3c3ed13cd404e2b08ef49e07121c7b14ef58ba23c0a676cced1845392e16e85930c5d34fe10c8e4a82cf059c0b2819299a7402443f8219117d13fe2ff84fe8b0b14bc69f45059afa334a27fc4ff0b0a1c9c6c287471de913fe28284fe8e1b12841bf870c8fe30b8c3f8501187120c7a807c2df19a1403650b8603046e16043924bb98ba6091c1758bb91e0d402e20284f69f8f0e244648d7d0822104c7e385248e730dfc08b8738991f12646475009844608744074edf8abe3c4216ac0711dbd0ade17182d484eb08fc06a82b704e9401e2ac84d4a00b08747cc500386da0cb2800c7170e2a1c8450b868b0d7e0b2a1f2c21d0a9615b2015c02d00561312174c2e907c93ffe1c483b49ffb043406b4ffb87fa375a7fcc0e1081e032a6a3c5d91a8d33de6c18dd689ef17f411c85c509ee33dc30742438486399628d859e848b172c2d982411a8e36c2121c2430489383e339859e851716cc11f82b91d9e09dc06a828a8ceb101433a430f9c1e0c3c73245818a0a16041634659871e11aa328c2b50cb201d231ac6350ca132fe2b38cbe9fef03640b982a88e670d7c3994ff58b9a16cc15c85fa9dbb073c16e824d049e3b7428b8395072635fc01d801c9fe7009c01481268e67027c39980749fe316c474c4fef8b6217ea768c58b1da13fb61af86489fd7158c1f14fe9839e36c61208db08d4b071c77946598d4a19627f3c2ad0ded3f9644484df111d3f8e15381269fc3172426a41ef806600bc0f74fdf8b1a164c2fd4fdd9b0637da351c2b506be1a8a4a1c54912853f6e26e8e9c9f6f00ec01e84da859708742a582cb1f6e39a244bc897043220927ecc875043222e27ebc2411f393f560ba86fe8e671ccc1fa4ee5829a064a37bcdf70dee3b927e9c53d097d391e12382eb1c8e3c427e8c5b91b453f3e26e85fa9f9b045c7cf4fcb822e339a7e4c5490ad538660e48ce08ceb128470c40058cea00126aac2491aa9094600c801b04a13f1e0e881cd00391b6e2d4852d0db614ca67ac603047213342e28cf49c6b16cc71a42cb83960b2a7e2c31700e20ee27e1c53509613f0617b8c789f7f102c2cf470d8a9e1c327dec13105fd3eee00d83211d313ee6125801c9f6f04cc1804fb58ac60e3c2924fb3831e0a827d8c53f1a413bae7758dd69f5f39f40934e198b861c9a0f5cd290db207ac2b581731c313eb61b683249e47088c7914fab9d1e04aa7d4c2230601062e0e6818b02ad3e9e1dc836307613e962b082ef19953e8e1f183770a110e661cc856c87cb0f94260836f06492766296852913b130c6058807a96bf30c45af8bd29f43106c6124f9f880e0dfc2314d6f8a9235ba676cb5b026a2f1a16cc2ed039e0b625d3c5b919d90eb620e8ba6874f0e9c1d685249f3b0bb472446db8db615aa7cdc36d0651131e26382da9f33152c2b54f9789d23e562e484d699db14f425f8ced09810ba60b2801c85ab0ba416a4ed59d323b541924f9186160c927c7c0410d660fd27c4c5b109d2388c7c1c4c109860d8c184853d06493b865cb84191911233e4678ee111253dfe08780d6868300f41a0801c9eeb06cc0c94f6f8a2e119a0dbcb95041a08540db8eb69e4b14a426f8efb0db63902790c1bf0461233e1118219119d3c5e05c82309dfb0c4c20a47378e6e148c2354ee1843a205276ec59d08d935fe1068d7f04293b5674c805906de05a42604ed38a5e078275bc0ab04613a8e2dc801b061a0f9478b82651df933b60b28cec9d33131478b8168899f1c1c2674e938b0e3b72742c4dd0ad539fe2e08cdb07fa18642818d389aab07340c48156861f3a7466683691b320c3c23644b38a62168c25942458b3a09146aa84668427152c1094e6f9cca11a42358413072a0072732c4111cbb0e4c2334e258a52389471cc6431bad38c62a382231391389e10c81c71b9938960ae81c91de515f608b861f0c3a140c280857d0e71)))) (q (q (ReplayFast.packedGroup 6 0xebc111856988f62172079c0770fba129c25286330a1a416c2f990571e5a13747ac8a950a36036407984f31ae60dcc1d78667111e3cfc46785691561199e25284a7110628e451f89d50446151436d45698a1a146c1d785890c2a145428e8297041e42b473e888f1e7e29441118ab307462172079c0770fba18cc28685890c2a15a438a86670be62a542c7859b036a0a840798b5900fa42b477c8f3f027142b625284a7110628e451f8f2505ca2462079c0f30c65416e82b8f2d0289415e25284a71e2b014c02884f29df31f7403b858f0b361294253837309e606d45ac82a500fa03640a08138911f2b8c24b849515563b645704569894a137454a84a9111e3e4c2b4488f894a129c4448ef9148915a628d850d094e14a482b8f15075e0fa42b485710a8a088c44750578a52415c51f888f07e6088c2b850578a52151477d85691fcb0fcc4414f1593be3bec42e4cc58a8a3c123eec4a7094a01dc0df86c31a4d01de54a858f0b1217ec03b87dd15eb12942538af509be050451f4af5828228e23eeca950b1e16242fd8cc500ee308428d859b094a14343ee8cc91b122a9c55984af14722bd415081b1046202e478a905b156d2bd625384a5148a146c2cc84ab0e462aa42658471156a28a479c84668fbb2a542c785890bf6331403b8ad3044630843ee4ad3894a129c7f247dd894a2afc56e84af147211c46be8a2881e714742cd82f705c60b6a03bccc515ea2b3482b87dd1576044c6c48ae7119e29bc5738097005e069428a851d0422083c14b81451522014c05b80af01e63cec58a8a5b161a36bc0ec80768fbb2bd46628acd034a09ec2c7859b094e12ac07e87dd04522c0c0f38723054a2b4c0a381770cd61a8415a82531a462a0a82bd0571f0241f63ee8abaa0af415c114505b87e6276a7abc2e31089331625284ab02de12942558cc51ead415e2c7859b03f607e41504f57894a12ac0b585891b8609d4028814515d32ba45574f4d894a12ac6624de395763d5c5554ac38b36147416d4a95952a26b456189230a3a166c31982e105b5314e0ae889295872a544d6863304a6129452484ab112605bc0ae82e315852a566298253094a292428d85990956224c0b7815d08da378c54a4dcd839208dc17d905b1b99314e4918c531b870b943194c539b86314c2528a490b12370c2c785fb0c6640cc6108f4d13c540d628d84a50a1a12a41b58ffb876a0caa6f1c1171465370e15584a514920ae449185ab046e224c0ae82591b433fec34b4c5389ba129452484ab1126424c29a8e35124616ac6e18237019a40d256dcaeb15b60bec5584b598a2a14740c2820e93bb156c1a18b588f430dc41ff479f86e236823c9c26705851e467dc89dc89071e54022804908c2120c3c8879f08e21e4a3cfc40b1e1d1e4623d878c8cff00f401c840b0cfd1e3e2e8840b214d173e2af838507cd120e2e7878f008a01243c88793090611823cbc049008a11823c8c4710f29173e2e787910f3d173e2e7853b0b62003402386150be60b940b48d2a8f2311f43ca45cf8776010c02483ff0f2e1e443cf8795007a00ec3ce85cf0f42314c42285c90be61362629c5310a9a137c82b87488b9f1e543ce83ef0f2e011c02485cf108a13cc26f862b19791e463c886310f411e463cb87910f2a0114021803d007617cc56b879d028a21141f7814109be314a3c8c795007a00ec3c88de30be617743a484d90f3a1b64422852920f9173e2ac85cf1f6d42ae1b3837107b942a610e8e9b07c9429e01c803d08a942962ec82490b3d32c62d884e91961428e0fa84f89c3b030470e416d807a05b2815d02b0e89428639486431c4d1ce60e5873896d304cc5b4509f8af2183a69dc5c31a75383e2d986090a360e547074e658c12399423342438b66182420584850ba2090c18f509d880a16fc27f509b9afa1824234846d071e0e4c1ca84931f72174c2cf50999a3a40da847c411082614448475025893e409284bc079076d4016394906120094256295860e98d716cc6358191036609ca849c1bb02d5074e12681d305b92d8e5b18c33026a2f5a69dc54f1a75254630989510ad53efe3048fbea12333340c783d70415423e1ca8389005541761f9852d07c932c62e785591962401a74dce9b060132c682e84d697432e8420e8cb0878b155c03f83c4a11b13346db8dc099af127c66b508b8a460eba66bc53519ad42262a985551135421e66d857ea10b15344224cf18baa0d0c6fd8cf101c2357a2bfc61f0c3a140c2bf4ff79fee10aa755c0531d55194604d81430ca1420e18e8bda994f329c6314e878bfe154c1bc8e86a10303640b984cf899e10aa83fc21b03d941f626f9054a0f7121c83cc38f08cd3ece2c685871f6533ce61f8ea7191126a611c8724934f1cf436c8212934b400480249978812045c2314845932e26944d389a90a8e21140a08cf2934f41e431889a6a0f311f44cb507786ce0d2283ac5cb0bf541ce05a823099e7088c6794d6f844635ba838c1cd1f6941be10e830082a7054c152506d82b234aa835c5470c3d2de61568b78a0d3171c317506781d2038c2e58ec29dab00540098ed4a0cb1c4439548d7839e235a831c15909ba34aa830c6d90d593f767ee84cca0b30dec284419b9a563dac26b41638336058a386c6010e193eee29e8fba9f6b18247da45338b5214ca4ecc52b13b1) (q (ReplayFast.packedGroup 6 0x3be0de822715fd02d652a80270106194c54e8aa51f0d020e5838099013e299c41b8a54804f009c02ecd73050e2bfa013c08314aa009c567805d151603bc33b8021006602d432280cd0b32166c57f817715ba025c533803700ca3d2205ac4a709520d3404980910bf22c341aa8b05068e0f245854091869a163c2cd8595094e162405a8b0881072b3c02e8a8b01de19dc01980210b1e166c2ca84a70b1202440418057022a04445848ab30136191404980b586a6113c29840918122191404980ad016e276a049ca77160d020e02e896b15150176198865b020e2bfc447808315ba017405a8a550126299c0fd80870022038a05ac08318e62b72049c65b15fe223c0418add016a0d340838331159e00cc010809301d2117458480fb14b502d602e81bd04b9017625384a900a602ac05c80b114ce2c1c52a805d07760efc6294083820e2b3c01980210a2a147425384a9042e067405a820f0d42198c0298083015202b41a38ab3160e2c1407b8f448cc7041c3508acf033a00cc0108a5d156603dc331864494bb041c0a246a1812202840a28ab2816b02d4048809d012e29547338a668cc71a8433140b5959e00842fa8b0d0d42297405a488f820e0cc456780330042079c4478add033a07a453380e30022021c04880a9015a2acc58380f70c8a29de1ae8daf0bf22c22447c1e7037a2b3c01085f5111e17dc1178b0d1612024407d80b494eb159c3314a5d81f617dc5844a5b8cee1912198c33105122bfa4b6ce81158919de0d086638bea2c32222cac51e9a2b72198c27b159e00cc33b86630042163c2cd8595094e162454582a901de02f406e841f02ee2b740ce896d12d6014c04884451a3619145338b0503d20cc473949db94ce04d4559496d81de02f406e841f0b1e166c2ca84a70b12015c08a8d1b16123a5c58244458b1e166c2ca84a70b12014c04880ad1a361114322496b828a247e559867b82622a720bbc1bd02ee089c5334177826a03b655981111b1102d601981a10c89025604a8d890556163c2c481130bf5025605a809503ce19ea04ac09501da03f46c48ab2812b02540bb891f033e3d340198ac51e96051c6cd417782ee09ec13e8e1d1515247e25284a7069a349c5868daf06aa02e45828d03161511165838351160905de1558f4d02ee09f45458a7b158a051c2c480f91e8e067c019858f012a223c31c866b02f23c8458684cb160a11141b385fa888b129c2548349088a2c2a447c4a5094e0d343508d2716191a861a68e8b06aa0ad64478b0482ef29ec07c819f158a051c12a81770cd61a8415a4095923e2b7404a8ab301223ab24b3c93f15fd025604a8aff14ce24fe0fd8228923f028404e8ab314aa236e0908af8906f146c28683af1cf91fce17d8adc8a63346c58244b399f604c40998a5c896329dc17d8a7480ef01dc252891f12ca12cc4b684b109ba168c2538967106e33144b544b3958601dc258891f094a2594255883721263c842598531157d12ce48f8077106e088c4b544b180ee129c48f8967094a259425884df12d512c603b891f094a259458184b112da20dc57e84b3159a14c60ae82e511b512ce25284ab1e9a05bc1708aeb05e512c603b891f094a259429885a315fa371c39e8db5096612c40ac893f00ee12944b289db0b36162454187f311b524fe18b80770a3614340918a5b076e0e8c49f4de7894e12ac0d881949b4f044c6c44cfb950e04dc5304aeb8a3a14542538cfb1b4d2b6e17a8ada923f18cc56182e513b6247c5758ac300ee379a790d0571e41247e56184a7215e0ab448f50af894a0ab417190aea163129c2558af7836a0652561cac315ed42be47488291236133435689230db23bea561cac300ee0bd2856c2f50429416e02b80590585276e31989db00ee416c02b80590586425e25284a91f620caa7accf59161d416e79d89da9ce339c41b0835f162139c67388b189eb32c542658ad09e830e5c1954f2d895612940b54e8b86b60d845844793821a1e4a6b9c4a709563c72629c34716092b4e25284ab1d01276e25584a51d0214342c489db0c2a18ca4edc6330bea17dc4ed8b0d082e2c624edc2e50bee314c28d850d15a6088c74583b713b635cc77c8ae3082e2b7277cc1bd1e2d3a2e639812316b1314e52184711afa28ca38ec71d15752d665ac8ae284d72924629892284bb041c135825c8df7390437d8dd69ae712946b98a391afa11cc5144d73954a12bc1cd8ac8954b29541cf8b0695332a440988aa4952f294455581d9154d2a1654b8a9905f62a4a52fca8514be04d45494af5836a064a54ac1a503522afa52bc63f0939277e24c8b0e911f129c254843906910dae1b58f3a8e47163c2cd84a709560a8c3918e8a8e3b3d0455346db8a36143484b4667961e2c141ce8a5684b303fc2f040f3846e096203bc07705722a5425284a701e601dc2fa85f7152a2bd444780430096014c38e80b70cce125436d488f9e6e02e4333888f1ae5276e25284a713be276c79288f695eb2a5403b85f5057608c467e8af5044635ce569814115752bd65738af515552d6653a841b15b9223e11184971555199e58c866715c51f7628685890242185236dcb1515c2199e1118ad281e728e451f89191e4a220a03bc4a7094a01dc2f990570fba3cb47ac8a950a3614342c486330c2a03cc74581b5215a13cc6b9888f06e6) (ReplayFast.packedGroup 6 0xffa08ac5d11cf1040e1998d3282030b9c09240ff890e022207dc34708a903e62ec85b3047e3efa07bc03b006e148c28b8214817f06d41b484d309e502f61b1904e816b001c18b8b5881230f34754407386e602fa032c3070669009e12984a5095609540b78ac8800f009c6108006805f09b4322402d894a129c2794029807201ca003c027094a12a47c9802706d6001c0148091019a009c05e8f2d1ce23cfc016806514de2c645668ae7005e03fc01181a30c961b9422d8b03026a107c63f8a9080cb1454286802d004e02f47968029000e02447388f3f0a36129425387d71afa3cec1b183e100ca02d451d8a350fc2138407b80f9158e394c69080fa81f30efc199825914d903de5878b110666096205ac091094e02d45878b1115922b8407f8023034e1784111833310f902d62b38a63077e2b7a032c4a5094e27d44fb84df13f100b601380bd0d863cea014c027005a00dc79d80291a9a019481a405d90a6274447789cd1e4a273a014c0271e7600a406680bd00a616642cd850d0b1218cc30a90970462416c02e80cb0a36129428684a90169017600885150a3a1c4c146820d010d00a60668027005200dc79d8053005a02f428a85990a3a166c25584a900ba019400e80f70c56021c07c8231041a35cc14680ca81f3001c013805d006e12a4255802d00ca007479f86311afa129406080f9153203ec26f8a1d08f228da07dc0071e7e288423c8a4081f3129c04a40f78a2a146c1ee8e8e80bb017401340d198f639aa05ec0591e7502d60918ffa8123028c53540838b1e166c25384ab0326065410282a280bb0dac0414007816a017401384a5095229847c9836b157602f455381a7004600dc01684a709562adc1af80f718422ae40038aab1bc6034405280910ce224b454380c11a9a019454b80f903663d5207ccaa902be094c6914091814a1b5c6108ab9094a12a424a8f4107f1001e610858f0b1217ec07b8037095212ac0168ab701f2027c5288065003a03045438c21157202f455380911552051c0558abb06be06f46878363156a108c00340f9817a2a9c0488aa9028e02ac07b8c2115722aec55b835f034e008c01b802d095612a407c8a5100ca00740608a8701ea19b413e8ab1155a07ec75940f9955200cc5498abb156e0d7c55381a700461294254805f01f219143298299065503e66108ab9020203d45568a871a46099c55740f7984203be5398419157103462c7858908ae17ea05ecad301a10176013805d016a129c1dd8bc5156a0efc05e405d804e129402e80b518b62ad202ec02700ba02f41b580ef023a020a077c36b14fa308420c8b1081a33084066c58f0b1217ea05fc4a5094e349a05ec36b156d02d60138eab1e7501761f4802700ba2a4c041811d14e23cec1b684191541020e28d84a50a1a12a47fd405d80ba11f402e84950b32146c236832f0a2a01f41f483e1094a12ac04189ef13e6425c42f88f902de05746108aca810711c402e40638c56124202ec4a509523d041a8809900c60fd436a865300ea04dc1f48c2100ba2abc5298a89015e03b202ec51b094a14342548ffb02422ae420c812314e500a62528c5a804f009c53d805d0182040c04180b5017a35f401440bd8b1e166401c803d08a102d60418b0b086e0176545891f004e29ec28d859908da146c286858900b900a6014850d1a9a035c36d8d2107a5025673d8a3d08e228b2041cd7d004e29ec28d850d0b12020c559805d823a047c02e4083804e29ec68e867b151501761db805c80e703046a6405d8c2a0f4a013c05d004e2bb40d481a50889017602e802715da03e40398a8b017a02d40688083012902d60138aed094a12ac12980b4812b02f40188b07004e2bb407c8021094e12a432e865f0cc2192c1a68daf06a22c141a4841f01ba09ec13e90b1159d01ce039865f004e2bb407c84a5095602545628a9d017e0344129816e812b01cc32f802715da32bc54e407380ba020c0394091836207e46ac407380ba2c1c039802715da03e4010858f0b12192c01a8b0501220d9c1b485fa8123008402e8b0700e6009c57680f90c9600bc5338035160a129c254834707ae2c2a039c34d06ba0d4415a8b0880bb009c57680f9019a00842cd858900ba2a7405f807304a609dc0688f4d0cbe2b7404a8a67005e025c32582fb156602dc0a28113020a024204ac027019a166c2c4807304ee3d3456e8aed094a12ac05682fb1566051402a816a80e7009c576807315661fcc4b38a6700e603ec5594073804e2bb405b8073012a2b3c6f3872301db04140a2407381de2b1454e80bf004e2bb407c80ed01a2197c32b8add11b629540ec807281df1294255816e80e7017c04e807281db009c57684a5095602d612a816f1589024e0f3822880bb12942538199035a2c341b984f2804f009c3298a9d0126295405a805d15b902d604e81771e9d01760768a9d0126295402e80270ca63d440bb8ef915b9024e46d8ab3153a097402e8f3d16150176010805d159e00cc04180ef15ba06741138ab301ee024c0f381e914ce3d4c05a4093960e29d4049822502ee295428d850d075e39f408a425d8266299a113c0ef15ba009c04186530a3614341138a550fba0ebc6be83d2844f05dc7a78a9c82ef129425581d912d903be07780b4822b299c07dc133153903be0778a6715f22a7409081331565))) (q (ReplayFast.packedGroup 6 0xebc02686c107c2150c0ef83a10a9a1d243a2863b212a1d1c36f86d91a5216f4007804906520ce43e2876f0ebe3364297821b04561bfa19cc5b50671132e01b803d029205fc02683df001a123c1c783e10a32150c0ef83a10a9a1d1431d90950b7a128423d87a50f6a1cac69084050f1a37843bb43a18292003401e803707be123c1c783e10ab60e8423e87f6874301340a4803d006e0f7c006848f071e0f842ad87c320721d2436c86c10ed605fc007804920ba1ec41d783390b6a0ca20efc149009a003401e803707be123c1c783e10ab6146436085730af2077c3ef876b08fa1fdc741872b1089077e0a4804d001a00f401b83df091e0e3c1f085190d82077c3b383a10b4a1fa21d0c5790ae63a0c12bc72b0f29077e01e803702920f7c026800d091e0e3c1f085190d8205fc0ef847d0ae635043a28a1704ae1dbc3958d210ec61d846eb875084af15cc6a087490d0e15e41d0872b1a423a0c3a987730e5e095c2ca43a188f61ed20efc573007a00dc0a483df009a35043a486d90d0e1684006848f071e0f842a186c102fe0ed4038833908fa1dbc3af852f038e086c0ef856b02b2137426f84c10fd90ce60a4803d006e0f7c006848f071e05fc1da86c1206600dc01c87f102420bdc0a08192801b0ce40068149099600dc01e817f14061e9c1d0847f0fa1132e238833887430114021800b1a42051406b8671024d0e7e2d78d42867300340a487ad140611dc3e3433785c61342193c1411bb508ae265856a801b052401e8037070a0f842ad817f075e1b04501804d001e012400687c70fca1d9c3ef85510e921d143a68d29142e1afc19484790b621fa430a82e305961e52006c14914060034238847d0fa1003601b803d029205fc0078049070a356c30a86c1076a0ebc5018043001a011c7d8812305c605a411582f7010217cc2388ee10f9608743b2404d82921fac0268a030cb501363f58337093212540a483271002158c3b880450086011c0248145045e08740264337864e052440085630ee21fac0228043008e05141178141043a309a193c7eb006e00f40a483e1070a0e3c3db84730fa50a762d7861482ff142c28883e08293052433687b708f61faa0a4c65d0906052414e839f02fe0fbc3d9417f80920ce4007866d064e0e7c0bf829d1aca1d2c31f8337082e411219bc045008600e45f281350cfd05fe1cf85530cba35943a486d107860ddc25a4149853a0e7c2a983390bfe00f401d800f006e01241cb83eb06f20c9c3108dcb16ea2dbc5ab8a6916da1b34368849307420c1c1a7870f0e92107c0a48e1f1c7a153419b867d02fd18861f580390c4219ec0a08bba8c430fac1cb8045008604d43388621074619fe0a28c468ce3010c004807a8c430114021814516450e7e19c829d08fa1efc1cf847b0f450e7e32e800f00920e2429f8e6286730a7423e84a5053a197401b83390b661a4c3df839f048219b43da83eb06f23fa43b7807f16ea188424985bb1f7d19b632e8483871212d21cfc29d06721a4c252865d0f7e0114021803d006e05140a0866d17ee124c07c82f486730a741cf865d007a002c01c848309a21fec1f7867f0d420ce409d86710926102c2e584511efe04a2350c03d007616fc2de87c50fee13a456b467f807a00e422b867f09261f145f58423198519fe01e80390cfd120e14e839f0c660a7432e8045008600f401c82e309060cac35086f1028a1e040a083ef0cda127424984570cfd120e0228043007a00e42418145028219b4249867f881619fa350c043008e08dc6b28745142e1ca46eb82c7038a12d428b87510462373a1cfc7bd028241ac3a686bf0602088c3ab429d8cba1eec14e839f09251a4e29d8d208cff172c228439f881600f401c85cb08a219fc46487ad073e12043f4439f801e012419287ad008a010c00480370072011c33b87d5063a01ec349813516da0e7c58e4693963e0e7c5f2467f808a010c01e800f006e011c024863311921eb419286770faa0c740a28c45188e0efc5a846778be6354214ec29d0cf619b214ec693006e00e459f803d16e20114024867f0f821184211829c8cbb00dc01c84910cba19dc3e387bb0cf619b46b287451aae1a4c59f81311f3d1a4e01e8039026a2f9c1df8bea8cf7011402181448ce300dc01c86708cef0114021814508e21ee40a0866c8ce312645ba813517d519b601e80370cc731445aa83bf1899197e24a8c508cbb1fac32dc4710fa5111e149859e86c30f6c1ea852484ef16cc13b4225815233f20bcc1071eba0a1407180e9088e3b0a0b0c04b1a3e35b207ac19d006203d41b0816104490016019800502f100be00f802e8caf17342fd4653853e38dc151464b86e23af2322c09b1f0d17e62fc90688c3f3e1424485f9840a333a2cac52f0d4914c60e8808500dd13861f983ed12f5116e0e7820c889f15742f18f971ed63e22222c01906910fe64d38ea087eb16ac719436b82ea34ea1b1c5290aaa35e46a2854c86ab185c3194351846e3a0a1a6ccdb20d50cd62d2869284b308d412c43319ace1aa2195c3fd210d0ad63a486d920910a662668d850e9a1be2146cd9f0c3d09f62a3856a84db137412ec5471a9d057e0af83b684b3127c6d4422782662d920dec1371779064e5fa8b4f176d05de2d2900a809b1184614404b809a012c0a28ff282d7073c395415f870a) (q (ReplayFast.packedGroup 6 0x6c40e782ed042922a605480ec8937126c6494801900222a248fcced0c56246a400c801026604c4596480196fe04dc598419383262002051c91f0136028c593491f9642027c613416d9eca05b42e783fe90f72e4443d8b34923b00dc053805a923706f43f54571892e323a2b7c57109ea15ba28fc223043a20320afc15f0801143e287851f07692026111821d101123e63c788db843a201a46bc7c710a60fbc42648a9965e2e1409a8b7c911f07446ef820e8f9322a43e488aa911304d45d748878c0e03943128ec283b3076413f4885826a2fc243dc135170521ce255850d0b361b4c13b427984f20392435c0ad010d218e059840090ab174c11f82a0908716c425f482390461952089c1131f15068630386050c65067e22380e2833b067c0d081ab033a31ba0d0c19f18d2068463b419f833e06b40d48c6c854f0a9c03d4837887e1542418c10902d9208e0d68fec806b026c01a802e8e27091c389481180363a62400cbab17ea04d45a14193832604cc0988b38888f10c422341bd8ff206f40988b3e8ff32fec0de8b548fef11c442846438392133432181de8a9f153c7764537839214dc84f82c68dcf045c37383fd1c1233823fac459109d09862d982608ecb00dc3b247f3829e05a23f8c51b0a2a0f823f7c011010d1fb67618f08837b04cc0de4151894a13147f8801702a239da3f5cb4117e604d45d4415582aa06523f2c82f01b621a23f0c3eb10c51f7e6338b2b03b2321a3eec5c10b7a16fc4a547c787e61f1a3edc54720851f6601c803b053d1f5e26f89ce8fab156c0cd47d388620a923e8c15102dd1f2e2d485ad12351f2645f83ed11611f1e1f688608e030fd43808a4c8f8b1ef44bf89988f7b13844b983ef12dd066e2e484e903351eee6168c1b04aa2e323dccbb1026a2d22263c2031ba61492170c5b304820b8426347598a7e0e7a13fc759111221ec13f886b0f7211c443943358b7e151c19a477d98c6325412a8b9a8eb31ef443d466f8cde339a27fc08f011a004c028819084ff1eec2df861d0e8e1a7c3be827f10621d6442184ff0f8909fe2df827f0f8b0b94411477d8b7e18743a386df0f8a1df441847c5883e1d6442184ff10461d7e11f85cd057238d484c8e3a8eb3050472788111bb6221227fc5bf0c3a1d3435f8745083e1d642388237009a21cc44385af02820bfc15688310ebe100c2d684fe8f8708dc16347c187261d8a3dec6310f7711f44434739880e1ce23dcc40b08f6232442a427f81b609fa25dc4bb1ac11c9600b84148587013c1614235846a180420480db0e4a1a7413f47b7847e0ae413b47b189be39023d6c8931fca21723d3c52d07e615c21ccc5470392088c6c987771d121c541cc47a58b5a08dc84e47a380ae381a3cfc52d07e6414a3cec30d06511e5629686d9073214223c8cceb0df11e3e111821911591e3601d814d0dad1e1e25285b10b3d1e0611f82728eff043c7c5477d81b608b22c1c8e5108e39044cf42c98b060b223bbc1c90a8e088c80b8ed2889702f41ec900308951dce2bc9094835f06bc772477180ce01ea3aec3011b6e1ca22eac3730bd90d0e1b9840081c3175c2ad8fb713ba0d0c721818d036a038435283911bf60f9c1b980ad1876016a070ce4313ba06d40c683430bae156c7db875d0896175407081090cba1d941f340f38b5605746e68da101e51dbe10d8f988edb180482c476b8bba1d3a025c52f00951d6e0dc82c28e9f030c7bf40218e9e1dac3e480210fea1d5c42280230eda1fe43ad87ef0392077c2a390168edb008431887f48ed711c43ed476984b637140f1402180421dfc3ad8537003e008c736873d0d0e078c0e481c7108a3fa43b440218b4a1d6c29b801f0046008448e873d0e761a1c34c81e304b607240e38235108a1da472787868ecf169484a404b803e008c81f4029809600a23b2c04b0f3d090e02582428ec7012c707416d809605b23b0c04b0f211d7e025909a8ebb012c6784757809641923a9c04b1fa11d460258fb88e87012c72e45b7809616da282c04b0a091c4e0258d468e23012c5dc470f80963b72378c04b1f8d091602582448dcb012c807434180960d02370c04b174d1b5e0258e6e8be3012c2f84673809619ca36ac04b16491b360258f068d87012c6d646a98096368a352c04b1ba91a860258dd88cff012c66a467d80963642338c04b0e2119b602587428ccb012c668465d8096357a32dc04b1aa518860258d4c88df012c23746158096340200ec04b0039016e025805a8ae7181c80d45518b3216442cb858b0dc1150e30588d6805b0dcc016434f89564292032c34f00c914c61c88530822b121408a4315881a0c52299c24b1ff109d62d98274899716cc70244438b6619921d0c5b31dd109ce2d9827286eb12143c743518b223a8a19cc5072075095e79d8442845716ac7a141df8a5e3bca0a4c30d1f25013631d8a17046e3a7c27e82c6801f147416e400d806e00f40a483df02fe0134006848f071e0f8436085190ab6003c3f2876d1d8e15443a28a1708fa1fec3958d210f3a1e046eb875c801f0524026800d007a00dc1ef848f071e0f842ad85190d8205fc0ef800f0ece1f7c2a887450c7608ac84a87e884571f042a887491b6a16fc11587d90d261df41a882568457137c1ba8317075e14cc3d6400f829200f401b83df001a123c1c7817f0996) (ReplayFast.packedGroup 6 0x2ffc09b8b5a86173e6c62d840d08a9069e6fc8f8d08a9020622e83b90c8e3abc1da830b1f3602040cd8f6b068e083c0d384548f4302b43d042f387be36f40ccc51b0a2a0f8a052c1990149069e0d382f29517082c6fa8d8f1a4a2ff4311801b01012a1e543847108fa22ea543c8b708f2230232ec52302ae197253ac563205a1b02538c2011a0d298e5898ae50ace2c6a52fcf81024d082618b80070412080c1d3427d9a82351413e4a5b997632fc645480b843a088c4054a53816e048452d49c996ea2d742b38b7a91d72f345f5856717e103ce3e289b1110a03cc47589c90f5923ce3e289b1110a137c71287c710ad23c647884df11e5276e766856c934f14a4297827e92df107413940f181e2315a263c4c709f123e65bb8bed026e305a446cdb91cd122265488c2a90f709fc26f888c906309fc26f887c8fd702f47b883e082a707340a9477f861a10523b8cd1d03251a861c286c08b1316242cd85990d4112ce2598a5e8d4f0b9c09446238a163a52041c0830c4604cc4444623968e04c459e45dd98162d9409b8bdc894707ec66f43d587aa428a1b3c5af05ca1d3a139c6a713b604cc0988b3a83f308740f641958fd606540998131166d06565a6813717690406804851f08e623e2042c51701621dc2041cbbb16a604dc5fc407b87ae07e426d400f80f6043c139807b001e020c32c810f0abe181c2ee85e908c21e5c855851b071a0e44061874f0ce639da041cce90c6201ec087800f0abe181c243862b0c4611842fb8deb0bd23ae4118810f08c20d9c3cb877f1a3a0f4c1c283b90d862a9451a83e102461d3c7a98ecf020101ee03d837108c20424674800f0abe06548348eb50f2e100430380830226021410180cb1fc5044e7a981268107065403d837108c204246748eb501061f8c43d81bd0ff210744ed407b99d20654007855f00f604240728e0d00323e942e98ccb052e1fbc1ef89a706ce20c427681c080f7003c2af819520d233a475c82310bba3ad42f9860700f6044c6e48f611ea6081425186e993ba1f5a03dc1271cfa1ba403d488789a60a920d3c59d05490656315800f19d23ad40d385e919d23ae41188eb50bee17cc311862b0c0e049c0ca8e7d110e0e2c7b948878d2a34bc439856714c521ce608813117c51a565298c22832b003c6748eb50bd218ac53b8194884b40246ee84750a3d09ce1b8846082270ee4323838506da095c18483dc81cf0e1429f83b4811725bc3fc400f81ce347475c8ce901ce17cc3d08231001e022c747811d123d022e3cb8ce901ce1dfc31887a1001e044c04480130772022a0a9c2f103ae09240a94113801e17cc4b58ce91d7208c43d0891e81cf044c07385e919d21e841398887071730845524273801e17cc4b58ce91d7208c43d08a9d010508be1dc801507161092089c0e70bd2003c83485150a2e142c67487a11d5e0ebc7478113032b2a1c0c940e799d218c43cb800f010601ec009808b8dae0f4a041cce91515003e2f485f70be633a43d086270c4618ac303800f0106043c3bf84611bd62a943b580c30116039c67f86951c6a048c1dc408b821e11841918ecf0efe33a475c82310f420ee451a8079023a048c080808b0325040610681b704e5020e31586230bd225ac3038127091a3a3c6be822e801f33a475c82310c4e18ac007810f08c237ac75a8d1d03260234044801114e23b3c7bf400f99d23ae411886310bd217dc2f986270c56181c007808d01120054009801103a23eb47bb8f5f041a401c0418207032a15047678df0801f18ac2f985f70bd218c44b58eb919d22aa40848f5f14ea00440638c2110e601ec0078100955318ac4b58192954f37442334aa58a1a146c1d74aa18a1a146c1db40cb8b3616640654a9d9d1e247a139c15504e508be7b9819283ef07dc1174a979f4a3cca3ebc7d7083a312c6128567188d2a4e1b6830d0101247e48f87f893df3d4c0c949dd93ba27bc2b38a91979a04c4602496b99d23ad20d3cf6d079a064a052c0a512d631640d38c7695173ad40934a87821229d253dca7b0b36399253dc96d1ede41a253bcf390fe127d60d88154936326c44fa89b107da273253ac60701ca38342e98ec2910f04244434a73837e3ada0a7c1c3041a053c0b74a71802601ac79a4a6f85d63962401c223043a200a536c95d07de251a535c8850f8a1f2410e875c94cf30f4531cc8705f6326a530c1331829297664b8b9f04aa3192050c0a1171d28b6295852f208d0286617825518390276050809c826b04d45b24967985e069460e48eb8f8e20b2442d01d07de23aa078c88516f5028e0518a2c814b25ac4b340a381e203f45e1856717a900c601980311765028605080a2813b028c052809d164527be60c813117e1247e0de891f13de159c4ee4a5b86e2057a4d3c3df06ce269a52ac71d152e09fa529cc430ace30f2528c38507c128d6289908a945b03c407e8bd08197032c3104251895209424f7c8851695277660a813117d5276e5a281351759269e2af83e307be0e341a4496f92de246a3ebc7d7171d25fe0fa822892df0bec5af496d8c0e1894167859e92d706ac0d181a9033231824b3c19912cd06763e8816f0956167a0ccc1991e3606724b3c1a5035a317a3ebcb8b0ace2e4a14dc7d71399016e2a2829a807700ec0d8805a92972f5409a8b60925b08a437782e70ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x1941b88f27040601941b88f271d7a280c05c81b11aba07fc1c283e9042e2b642f486330be618943038629091208a40f98e2f03f6333c76d8525085e3e0c2938573046603c404a8ec50a8a137c2b687170e42285c35f8ee3060205044ca41ff80ca0dc475e8f27070a10dc21c81ff0c0a14fc114897f199d07fe03283711e4e07fc101cf850c6507fe21c843700ca0dc475e8f27070a08a40fbc1fb199d07ae1f98068837b06f43dc87f8838740a43a1419f82123b0c0cf41b1836207da0d3c52f0edd06862968398833329dc0cc416d8ba629ba0b0c3870641053e1ba824282031f640b040fb8a9607aa07ac5b512a1029e2ce8350814b008c07a40a38a020ce2017c09b005d022e304850480f31824378406993fa0fb44ea40658bee01a408f80650c6601e4040c40b090a11a203cc069023e019403c81a102460db41dc83d280cb01a403c81a10b960d9c00380250c62048c61085f31b5e35f42cc84a70952117420f8de3013a0b9469180a5014602041dd89dd08662a3431c86c500ca2c3c33389df1f1d020624880fa80f301a42e5845d023e01e4431840107f6010c0568a0307a618141b3867f018212ca03cc069024601a408f83e90bd2117c2f985cb15422a74319860720221dac1b6826f04c62aac7e986230b3e10d421784d500f20e142e78765038605cc30f8aa880f31e84045406980d2345c03c83d300f218cc0a781a108be17cc03480810242172c22e838b014e3e146e4855f070a3d4c48e83dd1a1a081421786a704c2070a053c0790c6617cc0408121029e01a474780a70862247a053c14f071601e431981a10bd2117c2f98069010204840538aab06161a9a053ce8f123e18ca03cc0690102053c03c842f014e02040908079086217cc0a78069034d01e60348081029e05b421c8079014f0f7c0538f611cf901e60b686130c6217cc040814f00d2345c2f48e8f00f2298c0d0845f0b963b0c8338295088e082c0808c8a80f33a3c21c800d0342117c2f985cb0716167c761906706160a4c14a834f15ae082c32d80790aca40520b6c14f0be6020409080690b9611740b680810242172c03484550c2617cc0a781a10716069c4ee87f90d2a3d4c10181fe834f3a3c4ee87f880d3020409080690c6612240cace8f086e18ac0c94069829e06842f48081024218c40ca8a031d1e003421b842d08da35f403483930ec21d5c17a8192832b18c40a785f3086e10cc21680810b9611742488e430c62184c2f485f30242069c73e82e5098219dc3eb88310329069e2f981210c2606840d382e309220e141d783151ea6082434a88730ace34ba18ac6a105ee064a0d3c1210c2606842488385075e020c7a9820914cd02060d3840b08d202040d384850c6502062d781a71406102c3048081029e172c22f846d1afa11a42918517072a0e4c2428433086e00342f987630ec21354093813b028a3e04395805105ea363c53585dc834f02041e982e3034e053c0d085e90b960c5431982e70912157c52f83a587be0bcc1f1803d0be10c560d3814f0bd2020418a8631001a117c2f98e430342172c52f812707be0bcc2c48145087210bc19e805107560e942b185310ea2363a1d5c2f705ea14c43b04315834e053c2f48081086e10cc2168631001a068452f831514ea0e960808a90862b1fc417b82f50a621b041c68760834f02040d382e307a5069e04083d3029e17a404082e50c62124400681a10be6172c52f81a714b60bd4299867f088d069e24885cb08ba069c33b8315110a1ef44d88e2511ad0c5624883aa82db069c3744081829e02047ff901102d902060a78eaf08ba049c7c08081070a0ec41f0430b9c8a419a040c081029e143c757838b08be17a43198315061610dc788906686170c5404086330bd217cc0a783b91d5e0e2c2e58a6f074a18bc6b5830b12da32c429e8a93076a05641bb80951d8a2a1c212852f038e165464886810d1617947ea85fd14d90e960408633062a172c53781270bd2117c2f9814500a23e0422e83a4862b020431985e908be17cc09381450086053c1dc850f08ba08bc1c585cb05ce2aac18a830b0a7a1b84748840f04c10c562f480810c66053c1c582e71556117c2f98127028a01447c0845d0b9610b4219862b07420c521d5c8eb139204dc60a43a5886618ac18aca8b084a2a42040c1271f02053c287845d045e0e2c2e586310b5e14fc17282e3092217cc1da8387078e020452d416d8a7e18ca0a7c45d129602cc3f18863074a3aec1d58079062a280c0a78633091205b4762822315c905b6319855f09123e1430385e908be3b642e5845d098e14940b683e705a2011c21786a70ce6167a0a7c45f0be611744a58ebb10c617a43f18fd300f20eac1d280b31db2172c30282e505c618c40a78599079e429c310853315b50f3e21b83cd0965053e18a845f1db225bc0a7808b078f117c559414f879e1d941e384f9098e29c40a7418383060a924b7c45f1db210dc1e6896f1001252e22f8ed9024d20c611182fb028220c44a54ab38072419c21887609557181c22f906708620e822c4c51b0a2a2aac2c44aad885a23242484aab88720f9a260c6051a120cb42cf84c11ed237ca1b6c36d1e7617cc2f4876b04de098c6e18a930ae52aa64d380951d8a10942a2856d0e2a1a2c37f8a86954318142e58367153b30845504a91978e) (q (ReplayFast.packedGroup 6 0x40a1d2c59d08060ccc2e186df0e0a0e92058c0b11b750c8e2d884ef064510ae3c788588693006c1a441518b6205421d5c3330e7a0eac39d409f813e3e3a212c52f0436071c0f043e19de215b4038837720bd0f3e83083e4879708fc13b433b8ab60cec2758fe08193032477e43c7830e13b47ca41f9839607e21d8c603046e16b473a43af831e33fa1d6c5c319fe420476743ab8e0e1b7c1d2cff71a750e662ad8f9487173dd4154438790e238c44a740f7872a0e4c07b801c86eb0364215436d9e2a13cc30a837307bd0d9e2e485b11ddd0d462d6900c868f171411c8726868716fc4a441d983b231e215ac2b515450cf6664822905ce393c6d2433999920bca198c1d500dd0ca6366846c86431e8c76c41b9837205a20dfc1bf0bf50a5614a8c3c85270a4c61f4315981a2f7c09b8b6682a320440a841d9994e318c0ec8b28861702dc67e419f9ed6067a0c1c5910b3a060a183c5cd02fd0bce64e8c3f05f6322215ac131151d0a3e147801507950a9e22c8904853f177c2f581071ef50a56605813117b90a4e70a8c0c84df1fd41f9845910d9098642987c710fd097e5d0841708322e72128c3ad196d090e64984971855086629f8ffe842f15c461384951851058e15a906a80d301a40b1420b8b9a194a0fac18f053d04360868495092e30f20cfc7f3041d05fe2d98ee6821b32e424c8c3e816702cc05fc007082e2bea059c633033e02cc14e853f03ea043414e853f0a4e144c05f860502fe088c16d81290b261674123824f04be3f7c26e827d0b7e17044a4410d853a14fc08681f5944a11dc4ea410d817e04340bf812b00e21dda0bfca2108ee2742086c98b08ee25ca05fc87108ee214a059c6650c6602cc14e853f09a2082a059c633053a1444235829d0a7e144c288850b09a21814249846d025604a420980b31cfa348c06b817f1992043476880bf041e07d20cfc217033d080e2d78e44816702cc43180110405085e3328216833f123c0cf42178c660a7429f85130a1613440a08c39042e30cc24982f703620f341e48ccd0432184432b82871df2083a10ccf150685085e17a8215828230ca105c12b025239f468e819305ea082611f82b91c6a173481b420380ae035c09441ff80d2290a0feca170c7614da0d8c1b1092e126465941f585ee27ba0f9c1f30cbe31520f9c4970932331a0f5c6eb08c506c661b84951869067e61c84971969058e4f183eb140d051e00383a307362962059c0b3054d03ce02686b7145502ee238847b138d02e657282fb15e502c66c284bc807705041958d68804b00ec3188025000a290423c80b11441009601d8631004a02c6040803a804b11f4012409585de3b3a012c00500490196156879080770014032803b05c601dc520848113a101de23d847d13c100ee03280051b8600ec5018077012a26644e889f9122a009c43f4095812a11ec4d988f510b240ac6b2409588f625d203bca4308f6278a032c6331b860b8c764803b800a00ec03289990afa2882032c03b08e2263c43a890d008f05041958dd70d6a361417f83010e9a0ab410c8d650a9a20cc45c833113e100ee52184711465009e2a985390392375c7438d850af63792012c4711461001605c8631008e019405c82291e420b9428d850d012a001c18b83af094a129c002819903f6369c58080251a4606c41cd829b09322ac2012cda71f5d001602385f708ba019405c822903ce3c8466482e505c6146c2868095000e0c5c1d78f4d094e12a41a380050162048c01d8025162a2b445778ac91eb229f401384af02c5009625284a7110a23cc5414005808e12a4253845d068e02e403b85f70a8e019411481e71e420b94171851b0a1a02540038317075e3d342528217033e047c6918f7f0e4602ec6f38005136203cc38e4005957a001c0128a9f161e2b4452c8ac91eb2017c1838147000906c654c8aba833f01946648d89024d02e602380950a3614340038317075e18cc18f83d2812b0254318806501720dc4023858f0b323c9c04a8489214e1b5400383171e9a166c286815f14a6048c11482771a1a1a9a04ac065008e0fa4252821700ee151c4d3856d010b0d3438a4047812a019411486050b960d9c3098085008e07d46d383851f5d011e04a808500ca08a42b186050b960d9c023819f08660f843508da7072230c4093419f80ca02542f980851c8608a42b186310c0a172c2d782e3008e0f7c17983e3007a10bc19e852307221d844fa90ac810b019404a86130c0a08a40428195815637440fa408580ca33246c48065012a18c430986050b960d9c0ca8491024e2ab404284b4832b06f404a86050b5e06546208b69181d025604a8203012a067c2448632833f019449f8047012a18cc2e886070bd201946d3819f125a1d3c093419f8b6618cc31486070749065621d819e812b025420585e90c661744242837514f625143e082e6812b0f4c0328da7008e18cc30381b1012a06540934095812a18cc2b0860708be17a40328da71f4a41a483381fb037906c6091836d077106062a2894281e315840b681cf13ea085204ac22900c901a60f5806907de26da023c06506e23c9c05c8ebd070a0254664803b03fe14fc07885af0c0a0b8c17282291df23c5c4bf8ad90b9617cc2b18215053e011c0c08d2b03a21a94128832914a6064a078c605045207cc0fe8524812b) (ReplayFast.packedGroup 6 0x5ac41c82090a3a1d54416819904721d142e582e110a2102c3e0846c85c3045c2038e3e82d7088c10e880705c205ac1af433588e2214a170c223043a201c42d8fe910363a8439a8cdb1c9e0662104c223083e0694516833510b506961cf82e1041206941718617126e096415b88ab091e087429b439f85c208240d2827b0c2e214c7188dff11dd0b8623881a50a3a082412c85bf1a821d1c36f87490db20cdc1cf89c30a16214412e8efb09ba27146728fe084b31cac289839e8413069428e85bf0c3a1d243a3868704120b8447a42098f661d5c4e384090b7e17fc19b89d710b20964713893b056e22b20d2c5430412147420281a505ca181434989d710b2127c2d48cf5127609d442c851d080a275c2d4849f19ea141449d42098a86082428e85530b7e35043a686bf0e8a285c3a486d90d0e214c3d5802e8aa7147420285bf1a821d3435f8745142e1d1c36f87490db21a1c0d2845919b210a4197802f09ba3484349850b04fe3f8426f8856841314742df8d410e8a1d1c36f87490db2150c0d282e50bfe09742028853045a0364349820904fe20b424f85a913510d7e3fb8852834b14742df855311ea35043a486d9034a097440d41a58aa6147447a85bf1a821d3435f8745142e1d2436c86870eea206c017c5470a5e07243bb82230e36077c17e856d060206941af80fd005d154e3d2851c8a8714742df8973028218743a686bf10723ea44ba44b381d6031c259451d937214744df89bb20d61d3435f851b109d14de1148c828a670ff435a851a8a4b41ac66e851a8a3f285c31d87731b7514764dc863108fa26f228dc1411f5114560ef815901e9143e6fb82231ac514363a386f88847108c64f41038d1e040a282c5cd0b66125c10444f98b1a0a82277c5cd0b66125c76744cf9bf21e1a259ce1d1e02342a258c49f0b560172255c51f1fb10546302853b02a110ae3c788db085512a645d821d1461129e502821d116510fe0e281c2800f001c21f44a5800e3de214fc007053d0c1e00383068947001c838417f800e05fa24cc0071e25080e0038202892f001c7bd43d5800e0f5213cc00704f1122e003888e8893001c3f64443800e1daa0bcc00702f10e9e00383a686c3001c1b0443d800e150a080c00702010a160038284886b001c2b940f9800e03e2200c0070ec10f460038fbe879b001c83343c7800e3ed2103c007040d0ede003844280cf001c0334281800e0a02138c00704e10ece00384488743001c7614371800e36fa18bc00707410ad60038e44853b001c1e8429b800e13e214ac0070cd9030e00380c2846b001c68f4231800e10f2107c0070869070e00385248347001c2cf419990b23584416419581d603a4008804f0111057e0e18e64828f001c4a380f911fd050e66f8007032903be7008c548107020c2518294819b3a7442240cb871e3faa05fc3691b3102e63ee86188163155405840b78b3a070a05ac54b1a5901ee2ae83c680e7174c54b405d8b8a08d2028c5c3099d00d62af85f8805b156c03d4029820a3b62003c02d000e3b6c014402d800e00a405b8035019a3a940164035800e0c2c014c0b5005200944b580068053001c08f8504800f00d4028807300ba001c18b80b90c961b6c01484ee817300d405ac50d053a35f40038317154a0f4a039c035000e107453c405d80a200d42fb8ae8806b0144012803519d23ae4118403580a2009401a83711d960144012803506e21184084879719d23d9400383170db6032a01ac05d00a200942fb807320fa143400383171b5e2a9425384a920ee12942558eb9150a1b4c0d18123028e295405a849913be050c01a8a58816b1294253809185362742039c05d00a217dc2868007062e009425284ab1d7201cc3698a55083a12c2039c051004a3ae402e85f70a1a001c18b8aa5095635f41e986311cfa1b4c0cc848b0172166c13b82b480bb17cc028c0bf019a01740398ae9017e033402e802d000e0c5c286805106e6057c0488123017e017407780cd00e6125c1d94091800e0c5c286805d017e0334016805106e6057c09180bf019a017401681b500e6145428e80b519a6083c048840080bb02fc0668f21017e2ba40038317154a35f41db805d05ca0f4a02ecf37000e0c5c55284a5094e01721dbc007062e2a9405f812301de02d473e8a8505f604cc53243b395e20bec57142b5956e3cbc22a40bf817e04ac2828f31017e001c18b82670bea146c28683b71a460ecc2528ef914aa12cc1e682b4817f141409180be8767141400383170a36129428684a70a1e0ecc79b812b04ce01760a3805c8a1f141400383170a1a2a946be8123053a0f4a282c007082e107453f44ef955e2a6c0988a88834713bc54a81a3158110062008b1681230334048802c89df2a5456a4401800e106c54040498092010c200443f8bb205fc21f8d1089db125c65044eb8ba634421e6c3cd07f50e2e1c582a289ab30cc5eb8131180d131e6958d5102d2006c1924005800a003a260c5d9054912f65cb8c7504aa3172257c4d315e9124632383b50cfa0b72234c8870cad0d7610e8e9a837f31cc0df86ee86b30d746278359188d0d761ae83571891118e4ac895b06c6255a22fc4e9108507fe2e08dab19f101a603481fe88bb200c44b4455a03a111e4428e2a85870144161443982ba14d40f144339aee337472d41038b86))) (q (ReplayFast.packedGroup 6 0x122e07480eb00aa006400b819106d911a60548aa688a715242c24443993218ac64a44359f56114a218cd6b01520234043855f00d6392a20ec5610e81086e10d8bd282ff10c40bf42638b66098a20dc5f51fc100de01b8c2a87eb3044605856717fd0b5652682d508710f6e1f987e087ab0e5400e40678ac6019a1a6c961069a259431883d4869b0f5413f834d125606840058938869b151c4ab847d12c609fc1a682230e2a412c3ac893887ab258c23e895686a731f41a98c8087570be468a41d583aa00721d4c2c101aa132a108c62b096a018a103c1d10916081c108418984920622196c4cf06590e965c38c03083630021b7c4df04f9049668e812486db136c70184d6868f180c1a3431b8bb214da055c3db01550c661b784b685d3181c25742d78a42163a166c5c3075509c62e4846881e30bb4078426b8b220e92133cf2b06d902ae05583d484b717a42214105820a09c2125c2d7049e2532071c58709f1031e07180e9081e031c21a422b824e099c095421f8b4a143a0f1c5d70496068a0d3c5951dae069a0bec4130039052e0e482e8823701fc10e854907de142438a868b0d9634dc70b405f8c66017c3ac862280bf017c238899c82331afc28d405f8c42017c067c4711105017e3118e25095a1f2c1cb8923112609ac3ff87fd046e14d40e4805f03ba1a1436486990456293202fc6fb2142072411b8407093e180410f822102fa1c041fa831b06321a6c34b81e30d0e0ff432680cf08721334166811b00be046432a8679029618da0bec221043e14d41598dd703c61ab418d83a8829705f40a5422b883a096a0f1c1c902ba14d43248655045638e40f1417d899205f2115c05f00e9046e0e4823702ba14d42d5822b0ed2046c03a405f80be187a312c6bb0a35188e23b847113a9188623889188c3f072411b822b059a1ab46da841d14990d5e48c83f311ed010e2ec8042835b0d5c0d6461588f61204318899a8c2311e44c5460f8c1e229c30a889b211235943a486d91142184445146158c1e229c30a889d0b7e18743a686bf1146228428d88048c2b280c44f84711141183e4508631114a228c0a085a50c1d18461f785851009183e28788048b27164c2c884991d2518360d289d48bfb0fbc49945f9850e1e022f8cc5114c22dd20face9d0bea07d20bfc5d902fd109e0d289e2860704f421383028af3050428d850f0d6e15e42b845e585da01221e2c2e300850dae0ba836b06661c243858d870c820f122e7cbdf0c562fba2ccc5470b31171663c85c18c56320a2c7c5190a2602b414d427982b2077a084c10904f1030e0618ffc801300242c740c5801203120afc00902bd124600484908653002419440b3801202ca05bc009016d16de004865c8b3f00243e0459b8012423a200c00908011606004875080570024015449b801216da045c009011501e60048078848b0024122446f80121b9214ac0090dc109ce00486d681bb00247b3404980121b32022c0090d85010e00486a8807f0024338403d80120a5201cc00908dd0076004801c806f126c648400d8a8e276a005c53f06190026022800d1db200f4021800d008a002c00480370072035c4008127083a00fc1394043801a3ec402440018cc219ac00080dc801b0034306803d8c66160431580450086051401b803903250036006803c826b08dc058400d8c62003201ec5810ff61fa4319862b0c4e00f40228043006e00e40a28134807b00f401b83ef07e61efc52887b48b33364c38a825c8b0300dc01c867b037915d629e8ffe877f0efc646443b85123c046d9843b05e914262a4904c877f2d741df8c9083db10540d1407d843a14ac301854b039607b430785750af210b46dd807d0d5a1b6428483e506ee35220f6c1cb0a96180c39e87351a521b641fe81ed07ca160403e83e91f45162603e85888b1f16cc33981a28b130fa46e4457b8b8e390c00785fa8aef14b42b9c3f3079f0f3c39445058b5a19d21f6c54906f20fb41e144538ee204a21f0c54507de1c3422941eb86fe07aa1cecc3f1b2a32e2186c5470a5e088c0e48d930eee1c541f041eb822e0b2439a8731212a1abc2bb81ea835b0e7404f4135987a04d45ee40c58b6636c438982df04ea182c28282b905be38ec3058307018a38d42e682750b66091c6d887530a26075424b802b054a0c3422f81ae835306a40d6856a8ae3285c771456597c604dc5b545318c5630f2033c0670a611576094812d015f02bc0a2455598462d6c0998bfe8977071c104413197b204c461c44af929a398421dc5d10741108e25d843b1c190ebe242800e805f151c0178d4e821f0bbc1d7405186660142060c10f1a3a38740608d231a2610c40bf426384c6068a1a4c369095e134c1a4421b8846329207dc1c7043603ea2a9c02520e9150e57b8f1d0bf514de0bf823f0fa514562e787a289770e8469a448f874203aa216c88d1b7500be0d0802e881310b4007439fa00e06ba1afc5cb07a10b261fe811705921b9a170c5a321290826297822303331a1c36c851482d7134413f404d8446013442e863110b611f442940078572001a026c223041214740b588390332206c0ff882d0afa214420586090eaa280c4268d650e8a013442d846d072a0e4c2d7840083ff08dc2a382ad1cfe12ec0ff86b51f79066611182090a3a066407c885102d615f441c41998446) (q (ReplayFast.packedGroup 6 0x286a01cc6311406096400583bb007216bc1298847135a26643cd8799130a267c0a085bf00ca187441987490e961d342e68db50c7e1afc2c18a4d05fe0c0426e81ab06b60aac15982210bf6010422b86b3093a0e6c1fb40398c62280c12c800b071e08dc03a84270a7e026c0e482c70d5a36146da86870e9a0b5401c409b8c62280c005809991261e9443640758c620964005807508f621fa03ac23703920b1c3568d851b6a1a1c3a68075007300e45244075949a0e8c21c400b8c620e3c501800b00ea158c04c823704a6026c4418ee3039238943568a3909a2113c104809f8a8a28fa04dc38f1406002c03a8563013208dc0eb8563071e022c29f8568813312dc03d808b0a7e021623d81a480f71e944344075801608dc50182590c6201d425b807b007602c4407407b8f4a202a03ac229119e0bdc03a8eeb1bae072415586ad07fa1a1c35a81df0602056409d84bd1a3a34c203ac883102a05043ae400b84b2002c03a808504b2280c00580750a5e0964307821d045201ec3188fc080f70964307821d045218c44ce82f70282308c854812107d20fcc10c84d680eb183c2a5821d0452094c30b82f700ea007c63c84bb0faa1d248424075864e2102005c00b04b201ec03a80858c62212a03dc631133901d62b18a03071e18946da825904a618142d78631131201d442285c9033601ec0b889a302ba0cfc247893105ea036c5df400b8ac6280c12c838f077618142a380991c6214944c189291a9602143a488451b6a1ec4005853b09a210fc10440998ac6280c12c8253071e0eec302883d108216bc81c87490e8e1b6434f8e51105602142e688450132137426f827f02d6184c69581c3094606e43f98eb90bf502662b18a03071e1e7c0d2853f011502161298e9d09ba021441e8841033640e413f89a702c61d242d583e907e636d477f84ce810b021412e407584b2212c3d889a30a76022a030c2a3054a0bdc10286c08097074c0ea82dc808716f41b74033844614bc2a381c90eee16640d08e8d1de21ac4712806109ce0bf43288300803f1494010804300660d5400f83630c26273c1868f568067007c010804306aa184c03a80330b76026c0e3852f0a8e17fc34386d9204a03ec212858506ee156c03883e9204d00ce2a386190c7a1d2401986870096026c111852f0a8e186413e84330e5e1d2427384e501fa1a1c36c8425013e1612021c01f093e088c2a385ff00ea071c34387950849008600f809b038e0d8c24f852f0a8e0d542d7808504ba161426e80210086026405181a10172390c23188451c623584489874904821db41af8a1e817306842978547128213847188d6111f61d24120876d06be27b2051c099003e0214010804304ba13742d7809b0146390c81989ae814702642d7801f06c640cc4e7409983ce185c00f80850042010c2e5825d0a8e16bc1b18223209641ac3a487450e9a1a1c6948a170d7e389c0f7802f2066028c422809911e1028e3a486871c4e079c30b85cb04ba13742a385851c860b24223809985f2126a021c5af0132010c05c874d0d7e028a05cc54719f20d0c6a040a384ba13740f386170136088c2a386890c82361471386ff03de05cc01783991f2a25ec47d8519075502662d783630a8e02e43ee87490e8a1d3431e8687142e1afc019802f108a010c8198259034a11dc50f40438446151c82583bc8043007c042825d09ca139c2a38585038e0d8c11185ff04f609b4010906b0e921d1c3a2874d00861a1c69490250dbe285c35f8e270dfe41fc0f78099005e21141018403014605640ad8e3502f6240c33585bf060618e2051c5af01460ef681981a48087151c2d7836304461d243a2874d0d0e34a450b86bf03de00bc021884484db1734042801f04da41ac164c5470b0a026c111852f0e921d143a686871a5203ec50b86bf1c4e07bc2ad802f0f7a3ec446e426d8b9a14bc123906b0e9203ec28c82da813714bc04d808507c9026e2ff8075038e34a466b83bd20fd01d63a4906a803f0d54005c00b044614bc2a3826d03921ddc2cc8d9303423a34778830105fa1c54030809b01fa16142d7801f206601d43d7882284db09b4164825908ee149450e42c98a4a2652136c00b0b5e40cc29289cc8017002c1aa41e1851a1d2415586d904da154a005c2e304fe14944ca81a1001627320ebc5331dc50666111845f039214bc29f86310b5e18140cc8a29069a17341f08a0103c20cec68282c9079e0fa42dc8d7503ae1e740d143cf879e15bc7ed88c683c318c42978223039228a422f834d07c2280411b8a450a8a07841f4856d0ae21c5a0f0c1c9046e088c29780e700e2078434083fd1dc50b26164871487c315241f7837f07c214241e78a450e2a231c66686cb2081066611181c9046e13b426c854503321ab477144ed89b611c445e44db8392088c394854b03321ab226cc253089e11c4517403984a615f401c861d140616fc50a445f855a3baa124c53b04923e3422f433f82ba36d43438e410b2a137474e860e849313a426c8f6b1a55075e124858103ae0cfc6664043848e010a26bc1a512f1133e41c883b0a7e35d2265c4ed185d132608b866e807300e448544b78342002c0d241db82ba29347e281da833314bc0cc44af8c62244201cc27f131a375c1fe86b5143a146c5134011802e004401c4101831208d408081d10039) (ReplayFast.packedGroup 6 0x28cc43c89cb1222088c0e482e5005e255471d8e35060e034c0ac877f03be354434484dd0e421e9a017c1c9044634e432186ad02b21b6469584dd0f4d00b611186850e32077c83187a6804f000419b86311325008600f8021083e1d6404240218042007c013841f005e00b440c40278042007c2be8027083e0004486802f9f620212013c5bf0c3a1d3435f8745142e1d1c36f87490db21a1c20f800108b2101423d8429034a00bc7d8881e8043007c20f87a508f6069423880010eb220fc292898e803f0084318803100b2107c00f808b034a14fc013401f883e000402e860d08ee21c4510801f0342025c45b82b7131501763ac87a5132a21044cc807b1e4a40e4422833f0e9101660008a2500be28e2018c631004216bc20f853b00ea009c02c90330eb23eec0188a431106267404184db089e230a018c41f000218143d28841133201ec81c82230a5e151c2e680310e921b6407a8df302d21c940d14027883e246404581a50eb2009a02cc5ad0a7616bc20f80010c1a40c401c877f0106016404c8a25133a28fc15a84a100ba257a04cc00108ee025c101898a812f000423b83868117000423b8908810716b420f80011c52180c11b87a5110628fc0e484a10b86193c521852f00d101ee4ce884111c22664718892880eb00040a885db1aa100863188021083e01d2034c88304461a1c36c81df00d241b203acfb10c1a000423b8a2480d31374274809f0ad5008620f8fb10c1a01a423b800110e206844c582410a8e16fc17286190e9234a416d8ebf0a32073c06288b7129e31ac0108fd51f2e287a034c41f1f62183402cc00108ee2882021cc33192a0bec63c40398b920922005cc91092a324a000c6310002002c241402791c2208418689148003096401c86310002009c48a88e111de20840d08918804f000431882590016009c43f89d1148626640a589f8804f00040058259004e18c42d78043133a275444189fd1bae41846b7404384b2002c2a380430b0a1c5466d8d931aca25ea021c2590016181442081ff00f620bc20584b5072a0e4c200400180160964013863107f60504021805900020bd461e810b20e6321c23d804c80b3010c31882590072002c02c882911d21e14480878300c10166021800b0072009c3ed906b0e921b642c2847b1035010e31882590072002c021892311fa2094472814b11e9010e0a0800b00720964013863107f6010c000c141001600e412c80270c6216bc1fd860500020bdc1148c3d02163aac72f8b651976124c205835f1be6319c02c8c9b04aa2e9408f8ca880b3319c6438097022217dc14285f50506037465c8bdd197a31c43ef81e90149010e17a8833187a0ab464d800d858633f2000c00b0c6216bc30285cd0002003425a4001801600e401386310b9a05042d783fb0c0a01d4000853b09a23b54021840b069e009420084a51d320c24228404389263142018c5cd00b2015427882bb0bf6154c2304001807217342d78605000205bc0b88f0d0fa2067402a81830086125a000c039004e18c400580750b9a09ec0f381410b5e0fec3028c1d1aaa01a401182730bea17cc24984cb0142259c20f840b06be0acc2528291036211445dd8c1f0062048c05e8001010602741ac863880eb16bc00583fb0c0a042c7558075011605c42798d55199a09cc05f849303c60d041ca84b48117042c8398eab0b5e002c29d8ed5204612d428b8f91033e131203aceab021601a4263817080d316bc00586051aaa09cc249840b06be0a047ef855304b62972013c631001601c401c845504b21f146eb8d850e9a01a4013906b096a102c2d78605072a0e4c2008d8d1065009e6eb8d850e9a069483580271c9a27a201cc07504b20b943498d210a22119c205863100720bd46564075801618c4249840b0b96167c236407184c20f6c42683ef10b101860e486030a920fbc11185850a5e1c5c3908a170d06406435f871b058e3b4c1bc837d07020c0411e823b0c6a1912021c5af06bd01067dd81008077040c69d400d8a46145c1ca83931afe160407b84130345002e318803b04b2002c006881911c223a4016c52511c9003601d8259140618147d88d210d260b9426b850b0a26149c01c82f5096601040308999133a260c4ca89290446007c2df80db0086183c0068be1178e211418e81b707d2164c19d802d0fd62f6a030c2591f6211ec26b404188f6210201dc25914060e3c01d863100823ec434982e504fe00e417a84b308da0f64030807100ea02143d6407580ea25ac10a407585260c8465c407188ae09bc0598065864232a2030c2f50c1a1f94841404180760964318800b104220a4501881d0b7e18743a686bf0e9618fc3a386df02820e3c22c8e11045a336424e881701b20cbc1f4846d0b3a164472b8060807718c412c8a03001600ec11184b700821a4c172803905ea12cc032895f1dee284a032c14118f2362c61940418446072448389190a36050435d86bd0d0e18fc769807108b212741f4821906ad00ee0058a0304b200ec4918a1b0d260b9401c883305ea12cc77b403b94060a64419803b0d2600e201dc00b14060e3c48a803b08ba158c045853f08f6109a01cc2e50ebd002e3188a0304b2002c129838f007214ec3ea8ec70082211c4d689990b7a0504219860f0ac6022a020c603046e02640e482c70d5636143a6854d0a0a)))) (q (q (ReplayFast.packedGroup 6 0x762fb801f0042182416082b90bd6177c00583cd003a18ac243822b1d1e064a00ec46f0c120b0415c83cd022a0afc1398ec1003a3c0c2af82f1039a0f1c01a826504d20594026806d074e097a01ac1cd1e060e3c304818b02ae00d41028d1b06ca032a026c265025d00761158e8f03790026304817d0011002e2ef801f003a167c1c4859b08ca102c1ca838f20460e4c30482c1057217ac1e6813b0bee17d415581451b120c2c029846f068a0084803800b05fe1aec35b86d90c7603440b880fd010635bc07f400b801601343e28071211a088c419404d91f201dc026822308fe078a00ec609003e0b042f585df0bee17d400e801b0026005c004806f015e0514185805304120c940358165098501ae00d82c1028a014c0098017015e0c2c10483251b120764134806a84130ee414a879c80d70f64035406f803e0ae423782f50c5611aa00ec46d003e17dc160814500a60c2c1128d89015e0ae415f85f50826104400e806f066208bc28981d1064a0bc442186d303b301ac08f81d88407002c215847f03a9000600084a883ff000425341478002051a0f9c001054d01de000807683df000481041e980022a1a0f1c00110f507860008cee83bf00044ec41dd80020f4a0eac0011bb9071e00088d8838b000451b41b980021f3a0d9c0010f9906c6000878a835700043c441a5800224ba0d1c00112a5068600088ba833f0004465419d800222620cdc001116906660008980830700044f5417b800223fa0b8c001148105ae0008a2282d300043f341638002261a0aec00111cd056e000899082ab00045064151800224820a5c00112b904fe0008916826b000451e41118002251a083c0011335040e0008a1081ff00044e940fd800227ea07dc001118103de00088b281eb000450c40e7800225a206fc001148d03760008a04819f000446640c580022792061c001149d02f600089aa817700044f940b9800228c2059c001149502c600082e6814b000448740a38002209a050c0011369027e00089e0813b0004457409b800224f204cc00112ed025e000885a81230004409408b800221da044c00110dd0216000886481070004440407b8002212203ac001112101b6000854080d300044624059800227fa024c0011341007e2f58609003e05e403680590bee17d40348021022a18ac3138049056a1264161905b05a6017c67e819301fe023400a820d1eb606cc803815480d3000400f84870c65007e03686090bd601d400f806900f606f2034c06d1c1601642f585df0c1201d416782d10bea0444139846b00d2144414381571e1a12fc1968053028901ee2358659072a023c0448e4f058501d639b806d80020b9c02c406b84a2105c20c8ba280d31d6c7be815680bf000419e403f807e074c19482dd07260e5402ec24f003901662f586090bbe030c09481110ab9011e1df88b0807332a424a8caa80670c4c20983d4806310dc084402f905e000423e8834805b000476240278b1641d42268013115201b4013802d0baa07ca016c59700da01ac0e185910c5e1134009840b0b1614f4016805700aa037c7958e21040a37a2016c00114e6031c7d282431bba11d425540278b2216742b086290ab2157c57a808d0542013c68c4021800218ca00fc289020e0f32000c631004e008400f8869000211c443340278b5e009c01080010c0a00b44388141005e14fc7d887592066207c41f8875026a0cac835880d0d6a1c543a282ff142e0aac3e18553038a13f426e816320aa0fa442f80e71aea158c1d3402f800221c423d8850805b009c0108477066a1d642be84711081009e0108001019e21e2010c5af0042007c3188fb10eb240cc013802d005e0164521899d0a5e072470c80690d5900be2be89991306151c11181e120d500b629f800114422894186898a804f1d647d88631000211c40168911004e017a016c0010a4a263c48680471415009e02e8026804300b40108001005e02ec010802d005e11ec00089710c6207244e585470b32364c01984dd0d02270c13c8d2a805f00044e0898b144206843188a24805b18c4010802d003e000401780310a3a271c49a8e31048a23b2018c01f004200b4017800108f62824510894f1c620914484402f800200bc512402d8042007c0008631056e00b451289cb146622f429c83f3028242a2016c001005a270429289c6805b000412385cd0b5e11ec1e28a08804311dc010802d08e223bc4b982e513a200c449b84cd1b0a1d346b080748063072471a81590c62077c4ea86810a8e186a016c471003e1474010824511dd008600f851d0c0a008423885af0f561ea417189d1009a18c44ea85471c6224dc15b8247045222ac6418ddb051a08c4107813d027e0ac464083530bc10086238802d004216b42038601139e00c44e689d10072056469584dd0b3201d631889d48073013481784a1039208dc0ee86850c621c9c2de89d4806300b401084ad01221bea016c02104a611c401c89d11c4a2732010c9730c6225e42928974803f007c0108471000200b40188fb1095e017e00087590c6228cc43c8a291c4a264a018c0010c6200be23d89ca805b009c018805d0c6208dc301800110f2272c0e48a330aee00bc01688bd12aa178c2828a2e80bb0b142da84ad000240cc3188879033228ca018c00100623ec42574031883e009c00086050c62) (q (ReplayFast.packedGroup 6 0xe240198328815f030c2e380b305da3434049800b001e012c057802d0446182c7ce858d0b3a093c0638c891a62106408f8b96818f33240df8d890195030e05982ed1ad601ae035848c816701540f4405f8452024c7278fd700bd01ae77a81dd1f0a002c04980050b8e012c0358d950242191c24882dd0a2216342ce8fa705d21142035c04b01260b7c035822900bf017c2c68f9c80d7074c2e380b300963e140058093000a01ac7ce809f08b616342ce8e8f0a86049c0c38e1d0f2611442698fde80d70234698806b0aa902ce2b08229011a189c645406580ca30ca054c5a71fcd024e16c822918f2023600581d5044603ca02ac09300160874046862b00aa002c05480b3023e2e6420c8c928167170404640a98c5600146414055811a18ac444804b03ce3874089804b1c3a0234314862b0166171c305800b01860b3c00282d100aa031c05483b319c60e9406781311851033e0998b5c818f3874063836506e2049a063cd190a2a079202ac1e70016123c07480eb0bce015c02a804f0032005c0c881c1015214541ff40a987be02a2061c04b1c3a04a2054c037077e23ec07e8b791281023605485550152012c0f38d3100d7030c7c2806b011a163402780c6818703a4075804f0fdd02a60f385c701863d4c72f80a908623c0c0438d3d028a015c11781dc818700fc0258a911cc225341258f85049e048416e8d950c8e0772059ce1b0b66012c305862b01660f345e68889016605140548b5d026e301205ec3ef078500ee0e6803a81730bbc0ab40b385be0ea204fc2ed083900ee0098d7e801b121c6b5400b801a11f4005400d801a002c23c8a210902274401080338c56382a006c00b08f2288424089d107120ca44cc887f1cda1cd466d83fd001a15fc521400d801611e4510848113a20e24194899910fe39b439a83fd0e7a34a42d28ef50b8e365c50789f91fba10144ad8d3f1dc622fc119830f059a28ea005c171001611c405c400b804205c4006800b14060372005c00d090a102c0058f0f013d002e1dd8141001a1214205839707d60fec628846916ea01fc067901f1066002c65182ad029e0542006c17100ea030c01980b30076054406c80dd01ea0ccc2e1800d01ce101422c85ad1a661b74025900d0179036601d815101ea00cc05985c3094211c405c800d01ce01d406185d31e06121c76f907b05de02f420183b1019d00ee0198471017201d4061812b01ea0034073831708b2100c11f85b30166174c30380dd0076153c0b984dd057201bc08482a4806700cc0a88075018611c405c800d01ce156406f80bd0282174c303801d01b2033c177818903ea178c7d982351e32347478487ba81bf0bac01f40d983ce05040ea875c806701d406184710172003407385590282174c18b82b9021e1c4420880cf017a072c06f80dd06da01fc2ab8173031a07c401986910cd2361c09c8e1301b2027c27582111c15037e03a80c308e204ac05c40758c2e0082018c23f0b9a0c1c15c840306ea0a92006c27b001a01d405e400d84f6064c06180f501b600c417680af02e2050400640afa07a3e72006c27b176e38b40a882ad001a2f3a018c1930186171c07a827b02e2036c0678031016602bc0ba81410216064c061860704f603d424785510b6616c483d815101be12c405c40318326030c13d80f501b6065c0de862b0ab205c43038031045207545e34031806220dc81e8e61021a0f246ce41bd84f603d406d81930186065c2e38607037a0a7c0a1848f1c1a0d9c05c85b301be12c40a841bd845207545e641978ab2033c2e380dd091601fc0cb8b3f011e13fc00a836c832f18ac01f848c821708a40ea8bb51782042c0cb419384f6143436f883301ea38440b84075906603d40b88e110dba285c26680748287154483c40ab8156050a0c5c3f307de02820bec5c705e23c0a0bcc22308bd05de3158cc682db0bbc2e386070b660ae404a84ef08920ce20b2c1cd03a200220abc18f09c607d2097c10702d61ce407d40f381e611f42d2909510fd03ce23e80f3005a014444140f38e6a336c6b88d65005a11f44348a0310c1017e664805f018e154c539819281af0c847d282290405014623e805101ae03cc407412b890e1962079c46f104200fc175802f16f221fa06bc051101e210406b855f090e01f443f40d780a22104430880f0396334c43f8e170a3e1a32028c60700a2102c24285d1203e404c6b5802f10820c7c2cf882101620ab4079813b003e110c2f5843a80a321a424088530712014401780d7104211bc0bb884081af394434e863b1d4221fa028c8691f4a0bbc243801d10fe2184295805110423a7c39d846d061e09ac43e405190fe15241778317021e025442a840310fa03640b980508197049c095826301ad012e72782eb0c0e391c02580311c36348c0658229025d04c67d08b8a825f0bac77041158bd605e2065c2eb19a600fc255847503a9012e72382eb048e05b430380cb0932103c206804a819705b43038247093217d400e862705d63b3c2e382a91ed6123416e81d30a260e2c748833b08361e741e48a3503b902be07a8833019e03741b580b280d701ac16e40998b4e168c47140778db21a1c11185070a020dfc1c18ed30b0a1ccc6a7407192e611f404c406f803a17ea035c1cf1bf9013654885dd0ace15941fa40358c56135200fc1311811) (ReplayFast.packedGroup 6 0x1bc2748eb109e20fec0a08607003a00fc0098045001e035a009c08f016e004a022c663007603ba01fc6fd074203942248e550cc607fc01b403d8b62171c205848502bd009e000800b0006004400b83fb0b8e077c0138485203e112c01e80a1028e15cc07b403d87de0054660809d063a01a2013c141004e116423d851c807711640c14027801e0fec013847b0141009e1f781770739005e808800f002e009c01d80590306021422c8e2502da05ea01dc017004e269c00e856105de00ec808800f02820fbc1ce803d09ba415439086bf0a361164044403d801e00342e3806d1fbe07cc058816f054634743be4027802e40440a085c7004e0fbc00a819b00d21164202852900b612740cf86f50de6156436c8055142e415428387c309ba01b40ce4015802a046a013d011001e05040ff818308b2009c3158cf2802f404400785c70b62005c015806f09ba00f44d280f6807b046c2d885c7001e066c0378459080a1374274854f033d00ae29e85b10646171c303856105de407c2f1801d069604042088160802f0504297808507de005404882ef1f4a407c1d7808908b20e7200ac4fb09ea13f410e807f1c2e414405e4011836206ac088814b00c200ba001c00b001a0004001801101fa05ac083812f1f9a3e9437680071b0a3f2c09f4011802211c405d4011801a11c40ad81b9036601840454007891a181c03180068007052c23881a28003002c01f8003002e137400085f30bea179c015801100ba0054008803d08e2029201ec0010bea179c26e85f300560054008800d046e075c04581170162301a015cf850abe41a400a8011001a171c303802b02b605740b1847300e2011403d803d108a3c9402480418a7a0102022c1410c1e087422c8cf280570504006802b1f0a157c8348015002200342e38607005a00f44228cc50b4e010e23a88de807b07d48488cc9092d005e01f800300023e1426e80150022003400b88e1020e169c750873d1b6a21046628e41108a13a44ca4017802e00f423c8908807b14ac11b8e9f0e6a0ff4771802c802f04fc0b581031f961ab435786eb132e0dec03b80828003137400a8011001a157c177862b000200f400b80fb027e01ac2a5821d200208dc296856f085a162407f40178a5601f400b403d8c1e23841fc81068003004426e82ef001a0504000805d0057183c1ae821280030504008801505de00ac238800080570044006802988e2056a013cc551d4e324a000c00103421d740524017912a22dc08b85a71bd9000e01f8015001a02c400b8489001e171c00180271fbe012a013c003002e0aec315802720e63adc5b1402789aa0c2c112804c8007005c3038115002e122400785c70bf618ac0718003031e061401390730dde0492013c043115203b40148f0900a6111453a40038452023402180031e11005e2e38f63002a00340588fa500bd004e0098072802b181c2d982b9062e00547fa857b001e0094204831b1c6a3e940d74015862e0ae4008800d0abe171c30380151f0a1224070840d05de17cc00b829715ea11340098153053a077200bc0151f0a0bbc18b840f081a1224070823f002e14441c283910b6e00ac0dd8f15010e099a00bc317002a0ae42e3823f054a110415e85f31f0a0bbc206848909ba0044006855f0c0e0f9c1ee803d07d20dcc05685ed04ae01140438027011a15bc38b8a170c7603440b581071c32020a00ac23f062e0ae400885b30abe171c30380931f4a00541528497074203240278311082a35ec1f340159f4a171c7b183170abe0a5c1a48017082a3bf400a83e710d60f7200bc1b5047e0ae400b80d300e60f2c2748b94812708fc18b82b90b66171c303862b19fe3c2c277828b046a1124064804f04ea2e5456c841509d212e405381c304021554111802c80230044501801d001e3b4483d406d81f2003c7fa405f845202342e04011871e121c2e385e7002217cc00e8fa50abe181c05b894500be0f741f183691a3613a413880e5009e0a6c705806c80d704fc07d9005020d017e26e84871f4a00341f4808d0ade1b6438a86ad0d761cf434583010282017c07d82cb020d017e7368050807f00fc23e803f00be121c7058481126d017e01f805f00cf11e44a7405f807e002c0068475124e01762bc802c807f002c006814b0b8e11c40d1848700ba026c0d2814b028200bc7d4822303ae1aec11981c70db216cc3d383d109ba00fc037405d88e2382c0d1405587de152436886d9078237bc82a404b8c560a8a01fc00f004100f628c85231bfa0b5c1ee401f81f601fc07e4005800a007a01ac5b302fe108a00fc0350c0e04a4060801e806b003c21b803480670034010401b8c761d9a006c00d0452003466482ed1b12017c00d859d1f39006e00d8d6b091a0034664804b01d200cc00582ed012600142e3860b076e369401e803f00da10f4033838d1c92093402e403f8b8e182c3c3836701e100f60558a731fde01b200dc00d0066171c305800b00360bb46b59013007a179400e83af0096332403680e90b621e1c1b380f114e601ba00dc229001b00cc02a801b001a023401f865900160fec3e48c90807f006c315803e801b006c176800d0e1d006e0598d6b05da01ac05982ed0126002c0028d6b0066027c2b0845b039e012c2e3860b1a1a0d841eb806d1c4616c42a1801b002e09340f64033815e))) (q (ReplayFast.packedGroup 6 0x171c6c18ed305fa0aac1578009000a17ea004c1690a5e13742b5856f1f9215140d6813509d207142d48fc2800f00840048007000208e46c180f2800f00840008009047200cc003800f027e075c051400f800205e415680830282370426486b90d3e394404490110115002601080330012041c000815d055a11c40ad80b1003a110a004c001001211f44704009815203ca003c0210026005c083814b000e040c00a800301b6007c1fd8025001e18ac004400f8296040c06d83fb004a003c00d80111cc214c4075801901d2015c1a281950296040c06d80fd004a009c3158c0a804f181c11381330c5a0fb45348b6f091e1b3c21085a1068d00965f58e61032a17c200fc0170296001c08180db002a003c2af8487071e050c0be9069003a0094190801f065e086c0fb8bcd05f62ef2012c55f090e41a40018f1f03f62f2c1118082803f0c846c0808304462f24147891a80370fec5f48e61032a304c627813316e5005e23d8010802b001c00a816b034605540f080170f4603a422c800f0b9d005e0b5801107e6003c00b8cc70c5632e200bc45902a900560038015002211cc08140158002004430a823900220dec08b8f29132d001e00381dd0912222a003c007090a0772003c007002a0fec651801d03b900560008011055a005409f8477029e05aa00ac011055a050400a86151e46053c05140158282004430a8f2308e6022a008c0750022031407f8001002a01c411c800b03ae025a00ac07500220034062401180421694006807100023f74079400981b62f72003c18b03dd000e003901107d2001c0048015002e006c00f80030c5610d2001c3e9000e005400b84110b161644005800f003601bc008811d0b3a104c3048105003e0024315812d1d1e000c20c8314803f002c007801f0b1616440378009001a189c315801d0162009480482290aaa1bf4698401b802e0054005800f07d2001c004800d07de006c00f86270c5616442c580b100de007401282291012085a012c4110b22167403c81650a7a05240db83b9024609da00fc121077215d4755879c8037002c00a800f07d218ac01c40179192001a00ace0b000d004e13d800080230e241da8319077100262438e0a800f04ac040800b001a1ef400381ef0b4a002420284f7000100264f3851c800f002c1f983ef08fa0282001cb89170204dc5994001800600440048011000e000c0058001005a004c2bc801519ee3a8200ac90903d623ea009c02d001a171c30380130c1e18542b082ef1f4a01c424680b9002a010c4704015908a151411185a71d423c942f7873f0d7e18440a083ef060a25f415585b10081004e111800d0162079c11485c48023001c001800b0002004400980510a56088c00a81fd0af21adc38b87790ef623ec18082fd08a63f242a483f1027a06a43514015801a238446e8549002a0fbc23f860f0bde01c4015809880270044005800d000e000c29580011d421cf439a86d907fa004c26e80f31bae005c1f285850c1e151406640179d421cd41fe8dd704461cf43438db5001a171c1f487bd2022003c0ed806f0b6211f44ca4013801a005c07980b10446004c6428e9d0451005e750873507fa1cf436c8db50b4e0034295801709d203cc1118f051c823f2428187c312f9005e006805100273a8439e86d90b4e14ac1118cc51f9221142bc89f68023002c00380030002171c008800f0902004c1a685b100de13742748181005e3c146a785a70e42046446a4013801a0b8439e8db50d0e004c1f48017005e088c00d81db11a1006e712857911a9005e2fe89368027003439a83fd00261cf436c8585005d004e2818549124a1f0c46940118006102c2428f0f090211f449b40078006002c3038007001e00d42fb85f30022053c0044011804a0c5c11f84c11c6a0254217839e800f16cc001800b0002171c0098007002e01bc26e8011128215242d28f05005d00460a0800b0002000c00980070021005e000800b0006004c003800988fa019a003cff509ba00240038fa5002e006c38b4009862e10442e3823f01f23fd415c8607003e18ac3138cff09de0a2c0a68b9501aa332400483670972081c0b3401f9fea0c5c05f80f909ba16cc2e386071f4a007c37e8d1d092e1edc0f28e5502b203cc04681a7006e011a00fc229011a2222009c5b30006002c00085c70c0e04ec00982b9047e3fd426e801f01f2112476782a50c561e341e5811f0bf1007e0038fa5002e1c8435f906f03d1005e10981e88027002c09d80030023087c01740038006002c0068001002206940838199028215241f780150c1e01ec80f858502c61c7c22c8a568023000c00580010022004c00b81c50a52007c80f8031027e009c03640319c4a020a013c2ef0c0e043c79584ee803f03f42a480fb003e08740fc868d0c82285c3908729027e3a14036401781fa15242e386070b6200f4007810300de101426e84e9026a0ccc2e1872d0e061c2438583510dc6190409f8031075a05cc17780b501f5004e000800b0006004400685c70c0e050400b83fb004e16c401e800f00260bbc00e82350076025415180b1046601940eb88d6807705040728449199230f417983ef0075004e2e385b1007a003c03784e91d6213c41fd81410c0e004c315803f003a1bf41d080e5089239545fb803b05e500fe00e820a8027171c2d8803d001e) (q (ReplayFast.packedGroup 2 0x1b7c2848e110332058c5018028800703cc10f85a50dee0aac736873d0db2050409d8223001a18442e38003000a3f3c2b740098042001c004800101e6020c016800f011205040018e1108b21b1c24e400f829e00b2004c001047216cc1118ee303923c8c32181d70d5a0ff409d813d004636d434386d90d6a) (ReplayFast.packedGroup 1 0xb0012008400680070b66000c083807b0a3614bc1118021001a000435d86b90db2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22417 : (runProg 6 (evenMask 217) (s22417,get4 s22417 0) p22417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h46 h47 h64 h77 h78 h86 h96 h106 h112 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22417 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4720 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,Z5742,Z1167,Z1167⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7335 u77 77),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z304,(R (R Z5176 u86 86) u112 112),Z304,Z304⟩,⟨Z1368,(R Z6158 u47 47),Z1368,Z1368⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z7647 u30 30),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3527⟩,⟨⟨(R u4 Z566 4),Z5372,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z6578 u31 31),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2728 53),Z3780⟩,⟨⟨Z944,Z5540,Z944,Z944⟩,⟨(R u53 Z1887 53),(R Z7043 u30 30),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2927 57),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5081 u86 86) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1196 32),(R (R Z5819 u112 112) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2191,(R Z7424 u30 30),Z2191,Z2191⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u4 Z351 4),(R Z5228 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,(R Z6274 u77 77),Z1389,Z1389⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7718,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩,⟨⟨(R u78 Z692 78),(R Z5413 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1744,Z6781,Z1744,Z1744⟩,(R u117 Z2750 117),Z3832⟩,⟨⟨(R u4 Z980 4),Z5575,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1941 46),(R Z7132 u30 30),(R u46 Z1941 46),(R u46 Z1941 46)⟩,Z2946,Z4420⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5108 u86 86) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R (R Z5848 u112 112) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,(R (R Z7458 u31 31) u47 47),Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u65 Z415 65),(R Z5296 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1436 124),Z6358,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2608,(R Z7805 u47 47),Z2608,Z2608⟩,Z3620⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5457 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1805,(R Z6920 u77 77),Z1805,Z1805⟩,(R (R Z2805 u86 86) u120 120),Z3880⟩,⟨⟨(R u68 Z1016 68),(R Z5680 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1998 u47 47),Z7215,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3012 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5141 u86 86) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1319,Z6042,Z1319,Z1319⟩,⟨(R (R Z2290 u106 106) u112 112),Z7520,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3422⟩,⟨⟨Z535,(R Z5333 u112 112),Z535,Z535⟩,⟨Z1533,Z6470,Z1533,Z1533⟩,Z2670,Z3721⟩,⟨⟨Z887,(R Z5495 u120 120),Z887,Z887⟩,⟨(R u4 Z1838 4),Z6990,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2847 117),Z4192⟩,⟨⟨(R Z1100 u30 30),(R Z5703 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2026,(R (R Z7262 u31 31) u47 47),Z2026,Z2026⟩,(R u124 Z3086 124),(R (R Z4657 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5062 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R Z5789 u112 112),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R (R (R Z7359 u30 30) u47 47) u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z329 u79 79),(R Z5182 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1373,(R Z6194 u30 30),Z1373,Z1373⟩,⟨Z2444,(R Z7655 u31 31),Z2444,Z2444⟩,Z3534⟩,⟨⟨(R u68 Z581 68),(R Z5390 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z6610,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3791⟩,⟨⟨Z954,Z5558,Z954,Z954⟩,⟨(R u117 Z1905 117),(R (R Z7058 u30 30) u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2932 121),Z4361⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5087 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5827,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2213,Z7429,Z2213,Z2213⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z365 68),Z5247,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1393,Z6298,Z1393,Z1393⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7735 u30 30) u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R (R u78 (R Z701 u77 77) 78) u110 110),(R Z5424 u112 112),(R (R u78 (R Z701 u77 77) 78) u110 110),(R (R u78 (R Z701 u77 77) 78) u110 110)⟩,⟨(R Z1762 u106 106),(R (R Z6839 u30 30) u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2754 53),Z3839⟩,⟨⟨(R u4 Z987 4),Z5580,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,(R Z7176 u77 77),Z1963,Z1963⟩,(R u57 (R u42 Z2954 42) 57),(R Z4485 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5113 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1276 121),(R Z5859 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z7463,Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z5303 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6378,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2622,Z3651⟩,⟨⟨(R u1 Z823 1),(R Z5474 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R (R Z6929 u47 47) u77 77),Z1815,Z1815⟩,(R u53 Z2809 53),Z3884⟩,⟨⟨(R u53 Z1032 53),Z5685,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,Z7231,Z2008,Z2008⟩,(R u124 (R u121 Z3027 121) 124),Z4629⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5158 u86 86) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z6077,Z1328,Z1328⟩,⟨(R (R Z2344 u77 77) u110 110),Z7567,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3465⟩,⟨⟨(R Z544 u79 79),Z5339,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1590,(R Z6494 u30 30),Z1590,Z1590⟩,(R u124 Z2694 124),Z3735⟩,⟨⟨(R Z911 u86 86),(R Z5504 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1854 68),(R (R Z7006 u31 31) u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2880 u64 64),Z4233⟩,⟨⟨Z1135,(R Z5721 u120 120),Z1135,Z1135⟩,⟨Z2030,Z7278,Z2030,Z2030⟩,(R u128 (R u124 Z3090 124) 128),(R Z4668 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5067 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,(R Z5800 u112 112),Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R (R Z7368 u31 31) u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3195 128)⟩,⟨⟨Z334,(R (R Z5188 u86 86) u120 120),Z334,Z334⟩,⟨Z1378,Z6226,Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7675 u47 47),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3542⟩,⟨⟨(R u68 Z589 68),Z5396,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),Z6654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),Z3806⟩,⟨⟨Z964,Z5564,Z964,Z964⟩,⟨(R u117 Z1913 117),(R Z7079 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2937 121),Z4388⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5096 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5833 u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2219,(R Z7441 u47 47),Z2219,Z2219⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u68 Z372 68),(R Z5261 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1405 32),(R Z6314 u31 31),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2581,(R Z7743 u30 30),Z2581,Z2581⟩,Z3596⟩,⟨⟨(R u15 Z706 15),Z5430,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1773,Z6886,Z1773,Z1773⟩,(R u53 Z2758 53),Z3866⟩,⟨⟨(R u68 Z1002 68),Z5657,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u110 110),(R (R Z7185 u47 47) u77 77),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u124 (R u121 Z2974 121) 124),Z4496⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5130 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1282,Z5970,Z1282,Z1282⟩,⟨Z2239,(R Z7476 u47 47),Z2239,Z2239⟩,Z3372⟩,⟨⟨(R Z461 u14 14),Z5313,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1475,Z6426,Z1475,Z1475⟩,Z2648,Z3684⟩,⟨⟨(R u65 Z845 65),(R Z5484 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6938,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2819 53),(R Z4124 u86 86)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5689 u112 112) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2014,Z7242,Z2014,Z2014⟩,(R u121 Z3037 121),Z4644⟩⟩,⟨⟨⟨Z228,(R (R Z5165 u86 86) u112 112),Z228,Z228⟩,⟨Z1334,(R Z6106 u77 77),Z1334,Z1334⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z7599 u31 31),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,Z3491⟩,⟨⟨(R u4 Z551 4),Z5357,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6514,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u124 Z2707 124),Z3758⟩,⟨⟨(R Z916 u86 86),Z5524,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1862 68),(R Z7019 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2885 u64 64),Z4252⟩,⟨⟨(R Z1155 u31 31),(R Z5728 u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2040,(R Z7290 u47 47),Z2040,Z2040⟩,(R u124 Z3094 124),(R Z4694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5074 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1184 32),(R Z5812 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7395 u47 47) u77 77),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z341 4),Z5206,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1385,(R Z6250 u77 77),Z1385,Z1385⟩,⟨(R u46 Z2469 46),(R (R Z7694 u30 30) u47 47),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3566⟩,⟨⟨Z618,(R Z5402 u112 112),Z618,Z618⟩,⟨(R u42 Z1720 42),Z6682,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u117 Z2745 117),Z3828⟩,⟨⟨Z970,(R (R Z5568 u112 112) u120 120),Z970,Z970⟩,⟨Z1928,(R Z7115 u47 47),Z1928,Z1928⟩,(R u121 Z2942 121),(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5103 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5842 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R (R Z7450 u30 30) u47 47),Z2224,Z2224⟩,Z3325⟩,⟨⟨(R u68 Z379 68),(R Z5288 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1424 124),Z6330,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2599,(R Z7782 u31 31),Z2599,Z2599⟩,Z3616⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5448,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1790,(R Z6908 u31 31),Z1790,Z1790⟩,(R u53 Z2763 53),Z3875⟩,⟨⟨(R u68 Z1010 68),(R Z5673 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u110 110),Z7194,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2981 121),Z4524⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5134 u86 86) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1310 u30 30),Z6006,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u42 Z2243 42),Z7501,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3378⟩,⟨⟨Z493,Z5325,Z493,Z493⟩,⟨(R Z1497 u77 77),(R Z6456 u30 30),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2663,Z3696⟩,⟨⟨Z864,(R Z5489 u112 112),Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z6972 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2843 117),(R Z4168 u86 86)⟩,⟨⟨Z1088,Z5696,Z1088,Z1088⟩,⟨Z2022,(R (R Z7254 u30 30) u47 47),Z2022,Z2022⟩,(R u121 Z3041 121),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5171 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1339,(R Z6130 u30 30),Z1339,Z1339⟩,⟨(R u46 (R u42 Z2354 42) 46),(R (R Z7643 u30 30) u31 31),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,Z3501⟩,⟨⟨(R u4 Z560 4),Z5365,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6538 u30 30),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2723 53),Z3763⟩,⟨⟨Z940,Z5531,Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z7028 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2918 57),(R Z4285 u112 112)⟩,⟨⟨Z1161,(R (R Z5734 u112 112) u120 120),Z1161,Z1161⟩,⟨Z2056,(R Z7301 u77 77),Z2056,Z2056⟩,(R u124 Z3098 124),Z4705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5057 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1169,(R Z5743 u120 120),Z1169,Z1169⟩,⟨Z2083,(R Z7338 u77 77),Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z317,(R (R Z5177 u86 86) u112 112),Z317,Z317⟩,⟨Z1369,Z6162,Z1369,Z1369⟩,⟨Z2438,(R (R Z7649 u30 30) u47 47),Z2438,Z2438⟩,Z3528⟩,⟨⟨(R u68 Z574 68),Z5385,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6594 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u53 Z2729 53),Z3786⟩,⟨⟨Z945,(R Z5552 u112 112),Z945,Z945⟩,⟨(R u53 Z1891 53),(R Z7050 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2928 57),Z4309⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5082 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1197 32),(R Z5821 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2198,(R Z7425 u31 31),Z2198,Z2198⟩,(R u128 Z3243 128)⟩,⟨⟨(R u4 Z352 4),(R Z5231 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1390,(R (R Z6282 u47 47) u77 77),Z1390,Z1390⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7720 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3585⟩,⟨⟨(R u78 Z695 78),(R Z5414 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1750,Z6787,Z1750,Z1750⟩,(R u117 Z2751 117),Z3833⟩,⟨⟨(R u4 Z982 4),Z5576,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1942 46),(R Z7137 u31 31),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2951 57),Z4472⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5109 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R (R Z5849 u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R Z7459 u31 31),Z2232,Z2232⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z5297 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1441 u96 96),(R Z6362 u30 30),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2610,(R Z7820 u47 47),Z2610,Z2610⟩,Z3635⟩,⟨⟨(R u32 Z777 32),Z5459,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1808,(R (R Z6923 u31 31) u77 77),Z1808,Z1808⟩,Z2806,Z3881⟩,⟨⟨Z1018,Z5681,Z1018,Z1018⟩,⟨(R Z2001 u47 47),Z7227,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3013 57),Z4604⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5144 u86 86) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1320,Z6054,Z1320,Z1320⟩,⟨(R Z2321 u47 47),(R (R Z7522 u30 30) u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3424⟩,⟨⟨(R Z540 u79 79),Z5334,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1536 78),Z6474,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2672,Z3722⟩,⟨⟨Z888,Z5497,Z888,Z888⟩,⟨(R u68 Z1848 68),(R (R Z6992 u30 30) u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2848 117),Z4200⟩,⟨⟨(R Z1101 u30 30),(R Z5704 u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2027,(R Z7263 u31 31),Z2027,Z2027⟩,(R u124 Z3087 124),(R (R Z4659 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5064 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1176,(R Z5792 u120 120),Z1176,Z1176⟩,⟨(R u121 Z2121 121),(R (R Z7364 u31 31) u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z330,(R (R Z5183 u86 86) u120 120),Z330,Z330⟩,⟨Z1374,Z6202,Z1374,Z1374⟩,⟨(R Z2448 u112 112),(R (R Z7657 u31 31) u47 47),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3536⟩,⟨⟨(R u68 Z583 68),Z5391,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z6618 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3792⟩,⟨⟨Z956,(R Z5559 u112 112),Z956,Z956⟩,⟨(R u117 Z1907 117),Z7070,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2933 121),Z4363⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5088 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5828 u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R Z2215 u47 47),(R Z7431 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u68 Z366 68),(R Z5251 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z6302,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7736 u30 30) u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R (R u78 (R Z702 u77 77) 78) u110 110),Z5425,(R (R u78 (R Z702 u77 77) 78) u110 110),(R (R u78 (R Z702 u77 77) 78) u110 110)⟩,⟨(R Z1763 u106 106),(R Z6850 u31 31),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2755 53),Z3841⟩,⟨⟨(R u4 Z989 4),(R Z5582 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R (R Z7179 u31 31) u77 77),Z1966,Z1966⟩,(R u57 Z2955 57),(R Z4487 u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5114 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1277 121),(R Z5864 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z7466,Z2236,Z2236⟩,Z3355⟩,⟨⟨(R Z436 u77 77),Z5305,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6382,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2623,Z3680⟩,⟨⟨Z833,Z5476,Z833,Z833⟩,⟨Z1816,(R Z6930 u77 77),Z1816,Z1816⟩,(R u53 Z2810 53),Z3885⟩,⟨⟨(R u53 Z1038 53),Z5686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,Z7232,Z2010,Z2010⟩,(R u124 (R u121 Z3028 121) 124),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5159 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1329,Z6078,Z1329,Z1329⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7568 u30 30),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3477⟩,⟨⟨(R Z545 u79 79),Z5352,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1592,(R Z6498 u31 31),Z1592,Z1592⟩,(R u124 Z2700 124),Z3739⟩,⟨⟨(R Z913 u86 86),(R Z5505 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1857 68),(R Z7007 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2881 u64 64),Z4236⟩,⟨⟨(R Z1151 u31 31),Z5723,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2032,(R Z7280 u47 47),Z2032,Z2032⟩,(R u128 (R u124 Z3091 124) 128),(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5071 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,(R Z5801 u112 112),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z7383 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u4 Z335 4),(R (R Z5189 u86 86) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1379,(R Z6234 u77 77),Z1379,Z1379⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7679 u47 47),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3543⟩,⟨⟨(R u68 Z590 68),(R Z5398 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1703 65),(R Z6662 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2741 117),Z3823⟩,⟨⟨Z966,Z5565,Z966,Z966⟩,⟨(R u117 Z1914 117),Z7080,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2938 121),Z4392⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5098 u86 86) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,(R Z5834 u120 120),Z1235,Z1235⟩,⟨Z2220,(R (R Z7444 u30 30) u31 31),Z2220,Z2220⟩,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u68 Z373 68),Z5266,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1406 32),Z6318,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2582,(R Z7754 u30 30),Z2582,Z2582⟩,Z3613⟩,⟨⟨(R u15 Z707 15),Z5443,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1782,(R Z6891 u30 30),Z1782,Z1782⟩,(R u53 Z2759 53),Z3868⟩,⟨⟨(R u68 Z1004 68),(R Z5659 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z7189,Z1973,Z1973⟩,(R u124 (R u121 Z2976 121) 124),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5131 u86 86) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R Z5990 u30 30),Z1288,Z1288⟩,⟨Z2240,Z7477,Z2240,Z2240⟩,Z3373⟩,⟨⟨(R u78 Z472 78),Z5316,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1478,Z6442,Z1478,Z1478⟩,Z2649,Z3686⟩,⟨⟨(R u65 Z849 65),Z5486,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z6940,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2820 53),(R Z4136 u86 86)⟩,⟨⟨(R u117 Z1067 117),(R Z5691 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,(R Z7245 u47 47),Z2016,Z2016⟩,(R u121 Z3038 121),Z4648⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5166 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1336,Z6110,Z1336,Z1336⟩,⟨(R u46 Z2350 46),(R Z7633 u30 30),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3493⟩,⟨⟨(R u4 Z554 4),Z5358,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1601 u96 96),(R Z6522 u47 47),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2715 u120 120),Z3759⟩,⟨⟨Z917,(R Z5525 u112 112),Z917,Z917⟩,⟨(R u68 Z1863 68),Z7022,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2914 57),Z4260⟩,⟨⟨Z1157,Z5730,Z1157,Z1157⟩,⟨Z2044,(R Z7295 u77 77),Z2044,Z2044⟩,(R u128 (R u124 Z3095 124) 128),(R Z4696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5076 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1186,(R Z5813 u120 120),Z1186,Z1186⟩,⟨(R u42 Z2151 42),(R Z7402 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u4 Z345 4),Z5224,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1386,(R (R Z6254 u30 30) u77 77),Z1386,Z1386⟩,⟨Z2472,(R Z7699 u31 31),Z2472,Z2472⟩,Z3568⟩,⟨⟨Z619,Z5407,Z619,Z619⟩,⟨(R u42 Z1726 42),(R Z6702 u47 47),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2747 117),Z3829⟩,⟨⟨(R u4 Z973 4),(R Z5570 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1935 46),(R (R Z7128 u30 30) u31 31),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2943 121),(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5104 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1253 57),(R (R Z5843 u112 112) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,(R Z7454 u31 31),Z2225,Z2225⟩,Z3331⟩,⟨⟨Z387,Z5290,Z387,Z387⟩,⟨(R u124 Z1429 124),Z6342,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2601,(R (R Z7784 u31 31) u47 47),Z2601,Z2601⟩,Z3617⟩,⟨⟨Z758,(R Z5450 u120 120),Z758,Z758⟩,⟨Z1797,Z6909,Z1797,Z1797⟩,(R u117 Z2784 117),Z3876⟩,⟨⟨(R u68 Z1012 68),(R Z5676 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z7196,Z1977,Z1977⟩,Z2999,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5136 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1313 u30 30),Z6022,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2267 u60 60),(R Z7502 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3384⟩,⟨⟨(R u15 Z512 15),Z5326,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1498 u77 77),(R Z6458 u31 31),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2665,Z3716⟩,⟨⟨Z871,(R (R Z5490 u112 112) u120 120),Z871,Z871⟩,⟨(R u4 Z1834 4),(R Z6973 u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2844 117),(R Z4169 u86 86)⟩,⟨⟨(R Z1097 u30 30),Z5697,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2023,(R Z7257 u31 31),Z2023,Z2023⟩,(R u128 (R u124 Z3083 124) 128),(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R Z5172 u86 86) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1341,Z6138,Z1341,Z1341⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z7644 u30 30),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3503⟩,⟨⟨(R u4 Z561 4),(R Z5366 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),(R Z6550 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2724 53),Z3775⟩,⟨⟨Z941,(R Z5535 u112 112),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z7034 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2920 57),(R Z4287 u112 112)⟩,⟨⟨Z1163,(R Z5736 u112 112),Z1163,Z1163⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7304 u47 47) u77 77),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u124 Z3102 124),(R Z4716 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5059 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,(R Z5748 u120 120),Z1172,Z1172⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7340 u47 47) u77 77),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z323,(R (R Z5179 u86 86) u120 120),Z323,Z323⟩,⟨Z1370,(R Z6170 u77 77),Z1370,Z1370⟩,⟨Z2439,(R Z7650 u30 30),Z2439,Z2439⟩,Z3530⟩,⟨⟨(R u68 Z577 68),Z5388,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6602,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u53 Z2732 53),Z3787⟩,⟨⟨Z948,(R Z5555 u120 120),Z948,Z948⟩,⟨(R u117 Z1900 117),(R Z7053 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2929 57),Z4311⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5084 u86 86) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1205,(R Z5822 u112 112),Z1205,Z1205⟩,⟨(R Z2210 u47 47),Z7426,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u4 Z353 4),Z5233,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1391,(R Z6286 u77 77),Z1391,Z1391⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7724 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z5420,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R Z1760 u106 106),(R Z6819 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2752 117),Z3835⟩,⟨⟨(R u4 Z984 4),(R Z5577 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z7139 u31 31),Z1954,Z1954⟩,(R u57 (R u42 Z2952 42) 57),Z4480⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5110 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),Z5856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z7461,Z2233,Z2233⟩,Z3351⟩,⟨⟨(R u65 Z422 65),Z5301,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2611,(R Z7824 u47 47),Z2611,Z2611⟩,Z3642⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5460 u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1813,(R Z6924 u77 77),Z1813,Z1813⟩,(R u53 Z2807 53),Z3882⟩,⟨⟨Z1023,Z5682,Z1023,Z1023⟩,⟨(R Z2003 u47 47),(R Z7228 u30 30),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3015 57),Z4616⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5146 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1325,Z6058,Z1325,Z1325⟩,⟨Z2332,(R Z7525 u30 30),Z2332,Z2332⟩,Z3427⟩,⟨⟨(R Z541 u79 79),(R Z5336 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u78 Z1545 78),(R Z6482 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2678,Z3729⟩,⟨⟨Z899,Z5498,Z899,Z899⟩,⟨(R u68 Z1851 68),(R Z7003 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2857 u120 120),Z4224⟩,⟨⟨(R Z1102 u30 30),Z5707,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2028,Z7266,Z2028,Z2028⟩,(R u124 Z3088 124),(R (R Z4660 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5065 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1177,Z5794,Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R Z7365 u31 31) u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3158⟩,⟨⟨(R Z332 u79 79),(R Z5185 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1375,Z6206,Z1375,Z1375⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7670 u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3538⟩,⟨⟨(R u68 Z586 68),(R Z5393 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),Z6622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),Z3801⟩,⟨⟨Z958,Z5560,Z958,Z958⟩,⟨(R u117 Z1909 117),(R Z7073 u31 31),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2934 121),Z4376⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5090 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5830,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2216,(R Z7435 u31 31),Z2216,Z2216⟩,Z3256⟩,⟨⟨(R u68 Z367 68),(R Z5254 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1395 32),Z6306,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2560,(R (R (R Z7738 u30 30) u31 31) u47 47),Z2560,Z2560⟩,Z3594⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u110 110),(R Z5427 u120 120),(R (R u78 (R Z703 u77 77) 78) u110 110),(R (R u78 (R Z703 u77 77) 78) u110 110)⟩,⟨(R Z1764 u106 106),Z6884,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2756 53),Z3854⟩,⟨⟨(R u4 Z990 4),(R Z5583 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,(R Z7180 u77 77),Z1969,Z1969⟩,(R u57 (R u42 Z2956 42) 57),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5127 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1279 121),(R Z5865 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z7471 u47 47),Z2237,Z2237⟩,Z3357⟩,⟨⟨Z440,(R Z5308 u120 120),Z440,Z440⟩,⟨(R Z1472 u30 30),Z6394,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2634,Z3682⟩,⟨⟨(R u65 Z840 65),(R Z5477 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6934,Z1818,Z1818⟩,(R u53 Z2817 53),Z3886⟩,⟨⟨(R u117 Z1062 117),(R Z5687 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2012,(R Z7235 u47 47),Z2012,Z2012⟩,(R u124 (R u121 Z3029 121) 124),Z4641⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5161 u86 86) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1330,Z6082,Z1330,Z1330⟩,⟨(R (R Z2346 u77 77) u110 110),Z7576,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3488⟩,⟨⟨Z546,Z5355,Z546,Z546⟩,⟨Z1594,Z6502,Z1594,Z1594⟩,(R u124 Z2701 124),Z3741⟩,⟨⟨Z914,Z5508,Z914,Z914⟩,⟨(R u68 Z1859 68),Z7010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2883 u64 64),(R Z4240 u120 120)⟩,⟨⟨(R Z1153 u31 31),(R Z5725 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2033,Z7281,Z2033,Z2033⟩,(R u124 Z3092 124),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5072 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R Z5803 u120 120),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R (R Z7385 u47 47) u77 77),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z339 4),(R Z5201 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1381,(R Z6238 u77 77),Z1381,Z1381⟩,⟨(R u46 Z2465 46),(R (R Z7688 u30 30) u31 31),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3550⟩,⟨⟨(R u68 Z592 68),(R (R Z5399 u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,Z6666,Z1706,Z1706⟩,(R u117 Z2742 117),Z3826⟩,⟨⟨Z967,(R Z5566 u112 112),Z967,Z967⟩,⟨(R u117 Z1917 117),(R Z7108 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2939 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5100 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z5839 u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R Z7447 u30 30),Z2221,Z2221⟩,Z3317⟩,⟨⟨(R u68 Z377 68),Z5283,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1418 u60 60),Z6322,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2585,(R (R Z7760 u30 30) u47 47),Z2585,Z2585⟩,Z3614⟩,⟨⟨(R u15 Z710 15),Z5446,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1787,(R Z6898 u47 47),Z1787,Z1787⟩,(R u53 Z2760 53),Z3873⟩,⟨⟨(R u68 Z1006 68),Z5661,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u110 110),Z7190,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2977 121),Z4508⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5132 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨Z2241,(R Z7480 u47 47),Z2241,Z2241⟩,Z3375⟩,⟨⟨(R u78 Z478 78),(R Z5320 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1495,Z6450,Z1495,Z1495⟩,Z2660,Z3690⟩,⟨⟨(R u65 Z851 65),Z5487,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z6943 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2821 53),(R Z4144 u86 86)⟩,⟨⟨(R u117 Z1069 117),(R Z5692 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2018,Z7246,Z2018,Z2018⟩,(R u121 Z3039 121),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5168 u86 86) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1337,Z6122,Z1337,Z1337⟩,⟨(R u46 Z2351 46),(R Z7634 u31 31),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3498⟩,⟨⟨(R u4 Z555 4),(R Z5359 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6526,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2721 53),Z3761⟩,⟨⟨Z935,(R Z5528 u120 120),Z935,Z935⟩,⟨(R u68 Z1864 68),(R Z7024 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2916 57),Z4267⟩,⟨⟨Z1158,(R Z5732 u112 112),Z1158,Z1158⟩,⟨Z2052,(R (R Z7298 u31 31) u77 77),Z2052,Z2052⟩,(R u128 (R u124 Z3096 124) 128),Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5079 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1191 32),(R Z5817 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z7405,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z346 4),Z5226,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1387,(R Z6262 u77 77),Z1387,Z1387⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7700 u31 31),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3574⟩,⟨⟨(R u78 Z689 78),(R Z5408 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u42 Z1729 42),Z6723,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2748 117),Z3830⟩,⟨⟨(R u4 Z976 4),(R Z5571 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z7129 u30 30),Z1937,Z1937⟩,(R u121 Z2944 121),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5106 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5845 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,(R Z7455 u31 31),Z2226,Z2226⟩,Z3335⟩,⟨⟨(R u1 Z389 1),Z5291,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1430 124),Z6350,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2602,(R Z7785 u31 31),Z2602,Z2602⟩,Z3618⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5452,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1802,Z6911,Z1802,Z1802⟩,(R u117 Z2785 117),Z3877⟩,⟨⟨(R u68 Z1013 68),Z5678,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R Z7199 u47 47),Z1981,Z1981⟩,(R u57 Z3010 57),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5137 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,Z6034,Z1316,Z1316⟩,⟨(R u124 Z2276 124),(R Z7503 u31 31),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3412⟩,⟨⟨Z517,Z5329,Z517,Z517⟩,⟨(R Z1499 u77 77),Z6462,(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2666,Z3718⟩,⟨⟨Z882,(R Z5492 u112 112),Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z6979 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2845 117),(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R Z5698 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R Z7259 u31 31),Z2024,Z2024⟩,(R u128 (R u124 Z3084 124) 128),(R Z4655 u112 112)⟩⟩,⟨⟨⟨Z281,(R (R Z5173 u86 86) u112 112),Z281,Z281⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z7645 u30 30),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3505⟩,⟨⟨(R u4 Z563 4),(R Z5369 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6562 u30 30),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2725 53),Z3776⟩,⟨⟨Z942,Z5536,Z942,Z942⟩,⟨(R u53 Z1883 53),(R Z7037 u77 77),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2921 57),(R Z4288 u112 112)⟩,⟨⟨Z1164,(R Z5737 u112 112),Z1164,Z1164⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7333 u30 30) u77 77),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4717 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5061 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1174,(R Z5749 u120 120),Z1174,Z1174⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R (R Z7353 u30 30) u31 31) u77 77),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z328 u79 79),(R Z5181 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1372,Z6174,Z1372,Z1372⟩,⟨Z2441,(R Z7654 u31 31),Z2441,Z2441⟩,Z3531⟩,⟨⟨(R u68 Z580 68),Z5389,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z6606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z3789⟩,⟨⟨Z950,Z5557,Z950,Z950⟩,⟨(R u117 Z1903 117),(R Z7056 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2930 121),Z4349⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5086 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5824 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2212 u47 47),Z7428,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u68 Z361 68),Z5234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1392,Z6294,Z1392,Z1392⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7733 u30 30) u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨(R (R u78 (R Z700 u77 77) 78) u110 110),Z5423,(R (R u78 (R Z700 u77 77) 78) u110 110),(R (R u78 (R Z700 u77 77) 78) u110 110)⟩,⟨Z1761,Z6823,Z1761,Z1761⟩,Z2753,Z3837⟩,⟨⟨(R u4 Z986 4),Z5579,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,(R Z7140 u31 31),Z1957,Z1957⟩,(R u57 Z2953 57),Z4484⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5111 u86 86) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1274 121),(R Z5858 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z7462,Z2234,Z2234⟩,Z3352⟩,⟨⟨(R u65 Z427 65),Z5302,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6374,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2613,(R Z7834 u47 47),Z2613,Z2613⟩,Z3647⟩,⟨⟨(R u1 Z814 1),Z5462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z6926 u77 77),Z1814,Z1814⟩,(R u53 Z2808 53),Z3883⟩,⟨⟨(R u53 Z1027 53),(R Z5683 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2007,(R Z7229 u31 31),Z2007,Z2007⟩,(R u124 (R u121 Z3026 121) 124),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5157 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,Z6070,Z1326,Z1326⟩,⟨(R Z2342 u110 110),(R Z7533 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3460⟩,⟨⟨Z543,Z5338,Z543,Z543⟩,⟨(R (R Z1548 u86 86) u96 96),Z6486,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2679,Z3733⟩,⟨⟨Z905,Z5502,Z905,Z905⟩,⟨(R u68 Z1853 68),(R Z7004 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2878,(R Z4228 u112 112)⟩,⟨⟨Z1129,(R Z5718 u112 112),Z1129,Z1129⟩,⟨Z2029,(R Z7275 u47 47),Z2029,Z2029⟩,(R u128 (R u124 Z3089 124) 128),(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5066 u86 86) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1178,(R (R Z5798 u112 112) u120 120),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R (R Z7367 u31 31) u47 47) u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z333 u79 79),(R Z5186 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1377,(R Z6222 u47 47),Z1377,Z1377⟩,⟨(R (R Z2450 u79 79) u112 112),Z7673,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3540⟩,⟨⟨(R u68 Z587 68),Z5395,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),Z6630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2739 117),Z3803⟩,⟨⟨Z961,(R Z5562 u120 120),Z961,Z961⟩,⟨(R u117 Z1911 117),Z7076,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2936 121),Z4380⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5095 u86 86) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5831,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2217,Z7438,Z2217,Z2217⟩,Z3263⟩,⟨⟨(R u68 Z371 68),Z5256,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1399 32),(R Z6310 u30 30),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2576,(R (R Z7739 u30 30) u31 31),Z2576,Z2576⟩,Z3595⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5429,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1765,(R Z6885 u77 77),Z1765,Z1765⟩,(R u53 Z2757 53),Z3861⟩,⟨⟨(R u68 Z999 68),(R Z5656 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u110 110),(R Z7182 u77 77),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u124 (R u121 Z2973 121) 124),Z4491⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5129 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R Z5871 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z7474,Z2238,Z2238⟩,Z3359⟩,⟨⟨(R u42 Z456 42),(R Z5309 u120 120),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1474,Z6418,Z1474,Z1474⟩,Z2639,Z3683⟩,⟨⟨(R u65 Z843 65),(R Z5481 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z6937 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2818 53),Z3954⟩,⟨⟨(R u117 Z1064 117),(R Z5688 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z7239 u31 31),Z2013,Z2013⟩,(R u121 Z3036 121),Z4643⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z5163 u86 86),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1331,Z6094,Z1331,Z1331⟩,⟨(R Z2347 u77 77),Z7586,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3489⟩,⟨⟨(R u4 Z548 4),(R Z5356 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1597,Z6510,Z1597,Z1597⟩,(R u124 Z2706 124),Z3756⟩,⟨⟨(R Z915 u86 86),Z5521,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1860 68),Z7016,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2884 u64 64),Z4248⟩,⟨⟨(R Z1154 u31 31),Z5726,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2038,(R Z7284 u47 47),Z2038,Z2038⟩,(R u124 Z3093 124),(R Z4693 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5073 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5807 u120 120),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z7386 u77 77),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3211⟩,⟨⟨(R u4 Z340 4),(R Z5204 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,(R Z6246 u77 77),Z1384,Z1384⟩,⟨(R u46 Z2467 46),(R Z7691 u30 30),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3563⟩,⟨⟨(R u15 Z615 15),(R Z5401 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,(R Z6678 u47 47),Z1712,Z1712⟩,(R u117 Z2744 117),Z3827⟩,⟨⟨Z968,(R Z5567 u112 112),Z968,Z968⟩,⟨Z1924,(R Z7109 u31 31),Z1924,Z1924⟩,(R u121 Z2940 121),Z4400⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5101 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5841 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R Z7448 u30 30),Z2222,Z2222⟩,Z3321⟩,⟨⟨(R u68 Z378 68),(R Z5285 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1423,Z6326,Z1423,Z1423⟩,⟨Z2598,(R Z7771 u31 31),Z2598,Z2598⟩,Z3615⟩,⟨⟨(R u15 Z716 15),(R Z5447 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1789,Z6905,Z1789,Z1789⟩,(R u53 Z2762 53),Z3874⟩,⟨⟨(R u68 Z1008 68),Z5662,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1975 u110 110),(R Z7193 u31 31),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2979 121),Z4512⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5133 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1303,Z6002,Z1303,Z1303⟩,⟨Z2242,(R Z7486 u47 47),Z2242,Z2242⟩,Z3376⟩,⟨⟨(R Z490 u106 106),(R Z5323 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u77 77),(R Z6454 u30 30),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2661,Z3691⟩,⟨⟨Z859,(R Z5488 u112 112),Z859,Z859⟩,⟨(R u4 Z1831 4),Z6965,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2822 53),(R Z4148 u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z5694 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2021,(R (R Z7248 u30 30) u31 31),Z2021,Z2021⟩,(R u121 Z3040 121),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5170 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1338,Z6126,Z1338,Z1338⟩,⟨(R u46 (R u42 Z2353 42) 46),Z7641,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,Z3500⟩,⟨⟨(R u4 Z557 4),Z5362,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6534 u30 30) u31 31),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2722 53),Z3762⟩,⟨⟨Z938,Z5530,Z938,Z938⟩,⟨Z1871,Z7025,Z1871,Z1871⟩,(R u57 Z2917 57),Z4268⟩,⟨⟨Z1160,(R Z5733 u112 112),Z1160,Z1160⟩,⟨Z2053,(R Z7299 u77 77),Z2053,Z2053⟩,(R u128 (R u124 Z3097 124) 128),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5080 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1193 32),(R Z5818 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,Z7417,Z2189,Z2189⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),Z5227,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1388,(R Z6270 u77 77),Z1388,Z1388⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7715 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩,⟨⟨(R u78 Z690 78),Z5411,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1735,Z6756,Z1735,Z1735⟩,(R u117 Z2749 117),Z3831⟩,⟨⟨(R u4 Z978 4),(R Z5573 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u46 Z1939 46),(R Z7131 u30 30),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2945 121),Z4416⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5107 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1265 121),(R Z5846 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,(R Z7456 u31 31),Z2228,Z2228⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R (R Z5294 u112 112) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1435 124),Z6354,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2607,(R (R Z7794 u31 31) u47 47),Z2607,Z2607⟩,Z3619⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5453,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1803,(R Z6914 u47 47),Z1803,Z1803⟩,(R u117 Z2787 117),Z3879⟩,⟨⟨(R u68 Z1015 68),Z5679,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,(R Z7206 u31 31),Z1984,Z1984⟩,(R u57 Z3011 57),Z4548⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5140 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1317,(R Z6038 u77 77),Z1317,Z1317⟩,⟨(R u124 Z2278 124),Z7510,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3417⟩,⟨⟨Z529,Z5332,Z529,Z529⟩,⟨(R u78 Z1532 78),Z6466,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2667,Z3719⟩,⟨⟨Z885,(R Z5493 u112 112),Z885,Z885⟩,⟨(R u4 Z1837 4),(R Z6989 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2846 117),(R Z4184 u86 86)⟩,⟨⟨Z1099,Z5701,Z1099,Z1099⟩,⟨Z2025,(R Z7260 u31 31),Z2025,Z2025⟩,(R u128 (R u124 Z3085 124) 128),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1364 u31 31),Z6150,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 Z2362 46),(R Z7646 u30 30),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3506⟩,⟨⟨(R u4 Z564 4),Z5371,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6570 u31 31),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2726 53),Z3778⟩,⟨⟨Z943,(R Z5538 u120 120),Z943,Z943⟩,⟨(R u53 Z1885 53),Z7038,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2922 57),Z4293⟩,⟨⟨Z1165,Z5741,Z1165,Z1165⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7334 u31 31) u77 77),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4719 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22417 ok22417)
