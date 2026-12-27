import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39356 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 1144052852743716988) (lf 15503532199) (lf 15503532199)) (node (lf 127007486173379) (lf 1144040757645852768) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958091) (lf 972880883134988302) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 12819243151) (lf 1135001672419835948) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 140752723230734) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464107209818288) (lf 140752253567002) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7748434236364146507923) (lf 918834388602028086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 9371864823832450269238) (lf 31339772796951) (lf 31339772796951)) (node (lf 188024407965766) (lf 1022424878559035428) (lf 188024407965766) (lf 188024407965766)) (node (lf 69826975096895) (lf 8560081975002093977638) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805797015) (lf 119853210615815) (lf 10805797015) (lf 10805797015)) (node (lf 1024061) (lf 9298194953222417596492) (lf 1024061) (lf 1024061)) (node (lf 13134568226422340206660) (lf 140752723623998) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178785) (lf 972885284268572732) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 8043600165833586163756) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9372081021903331885156) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 972865490374623252) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758472331) (lf 125353386082309) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914660876304) (lf 8412634130898297126964) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364644900102929465358) (lf 1044959918052671508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 8560118000500578123808) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 1144014369836744758) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 1035927976699232310) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350227) (lf 1022439172344627238) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304359002353) (lf 1153022671488221232) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12819030159) (lf 1144034161046044762) (lf 12819030159) (lf 12819030159)) (node (lf 8523341879) (lf 1035941170838765646) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394278) (lf 118761215254608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391789) (lf 1153029269497610302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 9371864818334892130348) (lf 1400995) (lf 1400995)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 8523735143) (lf 140752253517844) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 94567060668460) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8486484157588052852788) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125265038) (lf 140754333909014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 140751985180704) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064574753816586) (lf 1080976069815566412) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825639465) (lf 9372026953419035902006) (lf 3825639465) (lf 3825639465)) (node (lf 6510338139) (lf 846777891659677752) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 140752253747248) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1035953265466703879) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 1135020364117508174) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66528037642281) (lf 17181671523) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178809) (lf 1153035866970128452) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253511) (lf 3506545) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 1080958476085887020) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 1044953870872936470) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1035926878395613236) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 1022421579755667488) (lf 132505178579089) (lf 132505178579089)) (node (lf 208915598770236) (lf 972880884611383332) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14832607387) (lf 1035941172919189582) (lf 14832607387) (lf 14832607387)) (node (lf 4228358171) (lf 981896877006602316) (lf 4228358171) (lf 4228358171)) (node (lf 193520556818512) (lf 1022431477239513148) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260687) (lf 990906279579484216) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 126452897874022) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560579) (lf 9298194960918998990938) (lf 6778560579) (lf 6778560579)) (node (lf 893003) (lf 1153025967607234572) (lf 893003) (lf 893003)) (node (lf 3293509) (lf 1044953874765250640) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286727) (lf 3424597) (lf 286727) (lf 286727)) (node (lf 8486322021408760414342) (lf 7527082324569524437036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177416278150) (lf 138546787582048) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056395) (lf 972886380693209102) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 7600878312461798129716) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 1022407285298987028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7305658338692754096160) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 981884783385329718) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8855364996966898057270) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540295950055555094) (lf 1022439172210409508) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 1720444884026638398) (lf 990895283255083046) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805764239) (lf 1035947769988956250) (lf 10805764239) (lf 10805764239)) (node (lf 4094074925) (lf 9372026965513663807564) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229124) (lf 124809066872900) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359011) (lf 972891881338437692) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 8855256905078282829868) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1135033558257041510) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 1153018271562596372) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 9298077846437966217268) (lf 16174686377) (lf 16174686377)) (node (lf 114912858267791) (lf 1022407285433204758) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549861) (lf 972880884342947872) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 981896877879017548) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 1144014369366736950) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1022418282294476848) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304291885296) (lf 1153024870511509552) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 855771900466610318) (lf 125351037239303) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325175) (lf 8486529207877977800782) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 972891881472655422) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3309929) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 8486430109994477797420) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698520779) (lf 1022420478901846028) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 1153011674626949142) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 1144008872412823596) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 9371927873127721943092) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1022418280818081818) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 6789194542823244169252) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1135019265209892940) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 8043708269816829296716) (lf 8120639513) (lf 8120639513)) (node (lf 8523620447) (lf 1022431476971077688) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 125353252028516) (lf 12013838499) (lf 12013838499)) (node (lf 1441184869865881632) (lf 1035947767908532314) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108608659625) (lf 140754334498910) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473723) (lf 140752253911108) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3424627) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1022408384407977998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363537) (lf 972865490777276442) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 1080962875676033076) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 9372026952319524274228) (lf 134702859493557) (lf 134702859493557)) (node (lf 1080978823360086160) (lf 118757994029088) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 208915598770236) (lf 972885282657959972) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12684894349) (lf 113258624122958) (lf 12684894349) (lf 12684894349)) (node (lf 4228276267) (lf 1035940071327137868) (lf 4228276267) (lf 4228276267)) (node (lf 1859683) (lf 1022439173821022268) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 1044953873154637880) (lf 3227925) (lf 3227925))) (node (node (lf 125906229502117) (lf 1144040758250029158) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 9372026973210245202010) (lf 125907571876035) (lf 125907571876035)) (node (lf 909355) (lf 1153035863212032012) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 8560289163674697580624) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 8412526040109193527340) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1035953266674679908) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 120960775733262) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 8486322028001467220020) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523139599) (lf 1022420479438716948) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056437) (lf 7010555469509138186272) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1026920777309929479) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 981884780768084022) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564262040) (lf 1022418281623388198) (lf 14564262040) (lf 14564262040)) (node (lf 141304358953151) (lf 1153035864956862502) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14966595727) (lf 119854821228549) (lf 14966595727) (lf 14966595727)) (node (lf 12685058221) (lf 981897974907617358) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 140752723673156) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 999917877149286460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 7600977387255553949740) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1144046255204139120) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1153025968144105492) (lf 15906676909) (lf 15906676909))) (node (node (lf 1216014781417381894) (lf 94564442800133) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1466419) (lf 8412643138097551884340) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1022420479572934678) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523817079) (lf 972881983854592032) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 112156629106695) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 9298185933928534933558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 1022431476434206768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 1153029268558086192) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619536014) (lf 131950455947360) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228358177) (lf 9371972923417646891086) (lf 4228358177) (lf 4228358177)) (node (lf 62129454243913) (lf 14765719651) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391797) (lf 999917877283504190) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 981879283209945132) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 972880883671859222) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 98964100350004) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 1022425977399590938) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264484920) (lf 1153018272636338212) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10805797013) (lf 1144026464464650316) (lf 10805797013) (lf 10805797013)) (node (lf 833265998702641304) (lf 8855365009061525962828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451407) (lf 124809335210040) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 7674701319752812838968) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 1144039658134208517) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1144034160576036954) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110461640) (lf 972865489837752332) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 120960776192070) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384593) (lf 3252619) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 9371972904725949218860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 1022421578547707918) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057660081) (lf 972880883940294682) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 98965107179572) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 7600977392753112088630) (lf 103915996881045) (lf 103915996881045)) (node (lf 119860928987282) (lf 1044959918857977888) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304224653501) (lf 972891879727824932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832279693) (lf 1135020364117164039) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371881738282) (lf 1144026463994642508) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 811043) (lf 1022425979815510078) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 8560289150480558047288) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113556504708) (lf 1144046255204073479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1035953265466703968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164704931299370) (lf 140752253452300) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3457357) (lf 127558114541672) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 9297969755648862617644) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 9298240002412830916708) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 8560289127390813863950) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 9371765743541136310324) (lf 3288703017) (lf 3288703017)) (node (lf 52232238784527) (lf 1022431474555158548) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 6936804522011184791584) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 100064484589622) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957927) (lf 981884782378696758) (lf 101717107957927) (lf 101717107957927)) (node (lf 190221820584010) (lf 1022425978204897318) (lf 190221820584010) (lf 190221820584010)) (node (lf 9445881521099734106302) (lf 6936804530807277813808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966546583) (lf 1135026961791287386) (lf 14966546583) (lf 14966546583)) (node (lf 138551150149804) (lf 981897976518230094) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 1022439174492110918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 1044956072446328892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 352291) (lf 8486421102795223040044) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 1022398488668962828) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 1153035863748902932) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 1035922481355735084) (lf 1171595) (lf 1171595)) (node (lf 450611) (lf 9298086853637220974644) (lf 450611) (lf 450611)) (node (lf 8781650092566125297862) (lf 124809066496022) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 990906277968871456) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1026932871938015239) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9298194941127789690934) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1044959919931719728) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 120960776011824) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 139646903238752) (lf 6509830161) (lf 6509830161)) (node (lf 4094107697) (lf 9371981930616901648462) (lf 4094107697) (lf 4094107697)) (node (lf 62129454227529) (lf 17181638755) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522869) (lf 140752253861950) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 9298140892434703007788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 1022439170599796748) (lf 1679437) (lf 1679437)) (node (lf 1958095) (lf 972886381230080022) (lf 1958095) (lf 1958095))) (node (node (lf 11879456911) (lf 981883683739484212) (lf 11879456911) (lf 11879456911)) (node (lf 11363464596172608782372) (lf 8855464075059188760628) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 132505178595533) (lf 1022408385615937568) (lf 132505178595533) (lf 132505178595533)) (node (lf 2089211) (lf 8560118002699601379364) (lf 2089211) (lf 2089211))) (node (node (lf 12684845205) (lf 981897977524863054) (lf 12684845205) (lf 12684845205)) (node (lf 101717040758936) (lf 981896875395989580) (lf 101717040758936) (lf 101717040758936)) (node (lf 17114587355) (lf 140752723574840) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 972885284000137272) (lf 3326221) (lf 3326221))) (node (node (lf 88253503491431971867082756) (lf 1080990363332509798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9298185953719744233562) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110232232) (lf 7231952416195958210572) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522881) (lf 8560289158177139441734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646761) (lf 3449251) (lf 1646761) (lf 1646761)) (node (lf 11879669927) (lf 9371981911925203976236) (lf 11879669927) (lf 11879669927)) (node (lf 121510062301381) (lf 124809066430478) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419117745) (lf 1153035864151556122) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 8486421108292781178934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 22817570836) (lf 1022413883442593828) (lf 22817570836) (lf 22817570836)) (node (lf 9445872513900345000124) (lf 140751985213476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990879889287708812) (lf 1144027563506122759) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1414164371210584090) (lf 9298185946023162839116) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1859747) (lf 124809066823742) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 990896384243122236) (lf 3326231) (lf 3326231))) (node (node (lf 10846928731713944436742) (lf 139646903238776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630151028807) (lf 1144039658134208608) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 1153009475066789902) (lf 1941707) (lf 1941707)) (node (lf 3440975) (lf 140753059381352) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 12282290339) (lf 1144052852273938439) (lf 12282290339) (lf 12282290339)) (node (lf 927851487757353094) (lf 131949449314400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958059) (lf 990895281644470286) (lf 1958059) (lf 1958059))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 16040583345) (lf 1144008871808794668) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 140754333843470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818464106941382832) (lf 6936714450018637217824) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220629) (lf 927841587722567734) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8043708257722201391158) (lf 34638441930791) (lf 34638441930791)) (node (lf 188022797156374) (lf 1022431475628900388) (lf 188022797156374) (lf 188022797156374)) (node (lf 1720444884563640414) (lf 1153018272770555942) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805797007) (lf 119855827910746) (lf 10805797007) (lf 10805797007)) (node (lf 4094074925) (lf 9371981929517390020684) (lf 4094074925) (lf 4094074925)) (node (lf 13134568226422340206628) (lf 140754334236734) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211553) (lf 990899682778054716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 819749696624312364) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1080990362460094566) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1153009475469443092) (lf 7315497005) (lf 7315497005))) (node (node (lf 11611021453) (lf 810742499852582956) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 8486421107193269551156) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 140752723279892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859763) (lf 1153022670414479392) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1144014369970962486) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 1080963973644025910) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 1044959919260631078) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304291885296) (lf 7010609521500759752752) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14966513807) (lf 1144034160575987719) (lf 14966513807) (lf 14966513807)) (node (lf 8523341879) (lf 113257751511118) (lf 8523341879) (lf 8523341879)) (node (lf 8781695141208057757862) (lf 124809066971216) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440941) (lf 972886383914434622) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 8043708252224643252268) (lf 1400971) (lf 1400971)) (node (lf 6107521035) (lf 1022408384273760268) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 1153006177068728342) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 1135001673023848492) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 8855419039062914973748) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092016033906830) (lf 1022407285701640218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974903) (lf 1044956070567280672) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 112158239719429) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 1135007169977974838) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034767) (lf 1022420481854636088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 1153043562209460272) (lf 3383707) (lf 3383707))) (node (node (lf 87650737709102135901454371) (lf 1035953267681312868) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969646010400) (lf 1144027563506466894) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108807751456828358694338600) (lf 17181728988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 120960776175684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3539313) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 94566053838892) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1022401787338113038) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510795824) (lf 140751985098774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 1035926879268028468) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 9371981916323250487348) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118984) (lf 1022424878290599968) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 25502392380) (lf 990895283120865316) (lf 25502392380) (lf 25502392380))) (node (node (lf 10805747853) (lf 1035941173053407310) (lf 10805747853) (lf 10805747853)) (node (lf 4094058539) (lf 9298140910026889052236) (lf 4094058539) (lf 4094058539)) (node (lf 193520556818464) (lf 118759873077308) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293455) (lf 1153035866164822072) (lf 3293455) (lf 3293455))) (node (node (lf 125906229436579) (lf 1135033558861054054) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778593349) (lf 9371981937213971415130) (lf 6778593349) (lf 6778593349)) (node (lf 892971) (lf 972886380558991372) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 140751985573968) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7600869300864496861228) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 139646433427552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1663147) (lf 1153030365788028942) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 8043600170231632674868) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854107422429315212) (lf 1022408384810631188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 8560036935707285307424) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 100064618610742) (lf 12147925139) (lf 12147925139)) (node (lf 34638307680279) (lf 927841586850152502) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777864) (lf 1044959919126413348) (lf 1777864) (lf 1777864)) (node (lf 14093884494345342271550) (lf 1153025969352065062) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12819112087) (lf 1035947770123173978) (lf 12819112087) (lf 12819112087)) (node (lf 8389107765) (lf 1135019264605880396) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 124809335308356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424547) (lf 990906279847919676) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 819749698234925100) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1144040757646000230) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 972878684514353172) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 927836090164428844) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9371864822732938641460) (lf 16174686353) (lf 16174686353)) (node (lf 131406606508239) (lf 1022408384944848918) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980549813) (lf 990895282852429856) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 981896878013235276) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675210) (lf 1022420481317765168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249059056) (lf 972881984928333872) (lf 17249059056) (lf 17249059056))) (node (node (lf 999887088542466190) (lf 126450683084805) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 2089151) (lf 8855464089352839921742) (lf 2089151) (lf 2089151)) (node (lf 62129454243941) (lf 140751447810128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 990906279982137406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3359083) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 927836089292013612) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1022421578413490188) (lf 13758980235) (lf 13758980235)) (node (lf 16175194319) (lf 1153012774138593302) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 819754097153851444) (lf 2214731789) (lf 2214731789)) (node (lf 31339638579221) (lf 1026919677798645812) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 1022420479841370138) (lf 62128917192783) (lf 62128917192783)) (node (lf 139654554501302) (lf 6936768495413189017636) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 14698111115) (lf 1135019264605519879) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 927853679867445324) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701903) (lf 118759604641848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 972880885953560632) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 125353386246244) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1080983764853325914) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 140753059471464) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 972891882009526342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3473779) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 8855464070661142249516) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386380) (lf 1022413881966198798) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507191877809) (lf 1153009475872096282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 98964099989509) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1135006070466347060) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080978823225868432) (lf 124809066577952) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141304224719069) (lf 990899681167441956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832377997) (lf 113258758340686) (lf 14832377997) (lf 14832377997)) (node (lf 4228276251) (lf 1080976068271931468) (lf 4228276251) (lf 4228276251)) (node (lf 827491) (lf 1044959920737026108) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 140751985377336) (lf 3277077) (lf 3277077))) (node (node (lf 6641602578041397330052) (lf 1135039056419192944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1135026961187274842) (lf 125907840311491) (lf 125907840311491)) (node (lf 811083) (lf 120960775716876) (lf 811083) (lf 811083)) (node (lf 3375437) (lf 1153043564356943952) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 8486313016404165951532) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 9298194966416557129828) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 999917874062278670) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176731336846) (lf 8855256909476329340980) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 52232238784583) (lf 1022421578950361108) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 972874287273082912) (lf 2007267) (lf 2007267))) (node (node (lf 10256632912558071889926) (lf 1035927978779656246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 8412697182392592056374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564262040) (lf 1022420480646676518) (lf 14564262040) (lf 14564262040)) (node (lf 141304358887647) (lf 999917875672891430) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966841505) (lf 119855693889626) (lf 14966841505) (lf 14966841505)) (node (lf 139100905971885) (lf 8412697195586731589710) (lf 139100905971885) (lf 139100905971885)) (node (lf 65427989127207) (lf 1022431477910601798) (lf 65427989127207) (lf 65427989127207)) (node (lf 3260709) (lf 1044953873423073340) (lf 3260709) (lf 3260709)))) (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 8043699245025388494892) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9372081028500401651824) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 972886381095862292) (lf 16980484301) (lf 16980484301))) (node (node (lf 1216014781350232070) (lf 94564442800135) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3691421747) (lf 8486430114392524308532) (lf 3691421747) (lf 3691421747)) (node (lf 122609439694991) (lf 1022424877619511318) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147495) (lf 1153025968949411872) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 112159246516300) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 124809066709040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 1153030368069730352) (lf 3195139) (lf 3195139))) (node (node (lf 999903581216882830) (lf 8926462048) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4228325425) (lf 8855473096552094679118) (lf 4228325425) (lf 4228325425)) (node (lf 66527500755017) (lf 15235514584) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 1044953873557291070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3506539) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 8412697176895033917484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 118756651851788) (lf 14698504387) (lf 14698504387)) (node (lf 1958119) (lf 990895282181341206) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 918833285130780679) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1135006070466150452) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 1022431474957811738) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161144) (lf 6936804524210208047140) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10805797005) (lf 1144026463994478599) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857256) (lf 927853681478058060) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604047) (lf 1022439173552586808) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 972881985465204792) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 1144039658604183652) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 8486529214475047567450) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461608) (lf 1153009474932572172) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408193) (lf 999917877820375110) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646737) (lf 3375481) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 8855473077860397006892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1022424877082640398) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419314385) (lf 7231979445490303877146) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 8043699250522946633782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2785348) (lf 140752723378208) (lf 2785348) (lf 2785348)) (node (lf 141304224522429) (lf 1153035864822644772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607381) (lf 1135020364855738446) (lf 14832607381) (lf 14832607381)) (node (lf 1414164371881738266) (lf 8486529206778466173004) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1876195) (lf 936853182742134846) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 7231979464182001549372) (lf 3227927) (lf 3227927))) (node (node (lf 8412526040113757855876) (lf 1144046255808168048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 1080989262411497568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958125) (lf 1153043559793541132) (lf 1958125) (lf 1958125)) (node (lf 3490125) (lf 17181671640) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 9372026978707803340900) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1153043559927758862) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 7600977391653600460852) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 124809066479636) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023635) (lf 7010591498306157215776) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 100064618807350) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 9298140897932261146678) (lf 101717107957911) (lf 101717107957911)) (node (lf 190221820583962) (lf 1022431475763118118) (lf 190221820583962) (lf 190221820583962)) (node (lf 9445881521099733975230) (lf 7010591507102250238000) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819062927) (lf 1135026961187028999) (lf 12819062927) (lf 12819062927)) (node (lf 1564735) (lf 9298140911126400680014) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 140752253845564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3506533) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 8855355984270085161004) (lf 1417387) (lf 1417387)) (node (lf 5302214723) (lf 1022399588180606988) (lf 5302214723) (lf 5302214723)) (node (lf 7584211047) (lf 999917874464931860) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 1080958477495304236) (lf 13892706443) (lf 13892706443)) (node (lf 417827) (lf 9371873829932193398836) (lf 417827) (lf 417827)) (node (lf 8191291231262545068174) (lf 124809334931478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1040503) (lf 1153035864554209312) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 1035940073407561804) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 9371981917422762115126) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 140749300326448) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 999917876343980080) (lf 3326211) (lf 3326211))) (node (node (lf 1297089471455625232) (lf 139646433230855) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094107681) (lf 1080977168320561230) (lf 4094107681) (lf 4094107681)) (node (lf 62129454227497) (lf 17181728984) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359031) (lf 1153043563148984382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335897) (lf 3441009) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 9371927868729675431980) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 1044959917515800588) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1153030366324899862) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 981883683873701940) (lf 14026940559) (lf 14026940559)) (node (lf 11363464596172608782356) (lf 1026919679140855860) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912858316945) (lf 1022413883174158368) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056411) (lf 1153022670682914852) (lf 2056411) (lf 2056411))) (node (node (lf 14832328853) (lf 113258623926350) (lf 14832328853) (lf 14832328853)) (node (lf 101716906541208) (lf 8412697194487219961932) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114587343) (lf 1022421581634715708) (lf 17114587343) (lf 17114587343)) (node (lf 3162383) (lf 1153029269094957112) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 1080990361923141639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 9371972930014716657754) (lf 14161633475) (lf 14161633475)) (node (lf 1080992018976014504) (lf 7010609501709550452748) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3547567) (lf 1153043563685855302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767374980) (lf 3473785) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243179) (lf 1080958476622889004) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 124809334865934) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107210014928) (lf 999917874867585050) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161207443) (lf 1144013269854748679) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8855355989767643299894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 22817570836) (lf 1022418281489170468) (lf 22817570836) (lf 22817570836)) (node (lf 9445872513899808129212) (lf 140752253648932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853200020) (lf 1144027564110495822) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548349) (lf 9371972922318135263308) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 124809335259198) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 8560145037491505184828) (lf 3162395) (lf 3162395))) (node (node (lf 10847144904496058220550) (lf 139646433427463) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912860231) (lf 1080990361923141728) (lf 6912860231) (lf 6912860231)) (node (lf 1941675) (lf 8191102044336818536462) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 140752388325470) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 1144052852877934716) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1135039055815114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 1153024868229808142) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (node (lf 12819193999) (lf 9372080991117006307372) (lf 12819193999) (lf 12819193999)) (node (lf 8117504253868195217548) (lf 1022399588717477908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818463007429755056) (lf 972867690203217952) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3556941843) (lf 927841587856785462) (lf 3556941843) (lf 3556941843)) (node (lf 34638441930775) (lf 927841585239539766) (lf 34638441930775) (lf 34638441930775)) (node (lf 188024407965718) (lf 124809066610724) (lf 188024407965718) (lf 188024407965718)) (node (lf 1720444884563640382) (lf 8560118003799113007142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112091) (lf 1026940570734198874) (lf 12819112091) (lf 12819112091)) (node (lf 8389107765) (lf 1080976068808933452) (lf 8389107765) (lf 8389107765)) (node (lf 13134568224772871192612) (lf 1022425980218163268) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244321) (lf 1153029269363392572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 8412535047308448284716) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 9298240003512342544486) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 7231862348601457147924) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758505101) (lf 819749699107340332) (lf 13758505101) (lf 13758505101)) (node (lf 11879686289) (lf 8855355988668131672116) (lf 11879686289) (lf 11879686289)) (node (lf 122609573945547) (lf 1022401787874983958) (lf 122609573945547) (lf 122609573945547)) (node (lf 1728691) (lf 7010609512704666730528) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 927853682350473292) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 100063611977782) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 140752723427366) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304291885296) (lf 972880885416689712) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14966841495) (lf 1144034161180262490) (lf 14966841495) (lf 14966841495)) (node (lf 1564855) (lf 1135020364117311566) (lf 1564855) (lf 1564855)) (node (lf 9076843046387410583718) (lf 124809335406672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 990900782423916606) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 927836087681400876) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1022413881831981068) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 972865490508840982) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 1135001673158066220) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 981883682867068980) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 1022408385213284378) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 140752253616160) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 112159112495180) (lf 1269899) (lf 1269899)) (node (lf 8120639541) (lf 1144014369366933558) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 1022421581366280248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 7010609525898806263864) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1080989263820882020) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969645944864) (lf 9372081009808703979598) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 132506789404901) (lf 1044959923018727518) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 1044953873959944260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3359091) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1135001672419639340) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386436) (lf 1022405085873045518) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488242360368) (lf 140752253534230) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027202705) (lf 1035926879402246196) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 1080962874669400116) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 1022425977802244128) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 208915598770236) (lf 1153024869706203172) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12684894357) (lf 1080977169192976462) (lf 12684894357) (lf 12684894357)) (node (lf 4094058523) (lf 9371927886321861476428) (lf 4094058523) (lf 4094058523)) (node (lf 1585320401457250336) (lf 124809066807356) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 120960776077368) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 1135033558995271782) (lf 99517413531813) (lf 99517413531813)) (node (lf 6778626117) (lf 1080983765390327898) (lf 6778626117) (lf 6778626117)) (node (lf 909411) (lf 1153030365653811212) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 999920077514719312) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 8043591158634331406380) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1144052852273938528) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 972891878251429902) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 819754094670823476) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854109071898083468) (lf 1022413882368851988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 203417570787378) (lf 6789194540624220913696) (lf 203417570787378) (lf 203417570787378))) (node (node (lf 12147957909) (lf 1026920777309929477) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 9298086854736732602422) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564262040) (lf 140752723410980) (lf 14564262040) (lf 14564262040)) (node (lf 141304358953199) (lf 1153030367398641702) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966595735) (lf 1080983766262743130) (lf 14966595735) (lf 14966595735)) (node (lf 8389107757) (lf 1144026463994839116) (lf 8389107757) (lf 8389107757)) (node (lf 8707908163813707907236) (lf 1022439174357893188) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 1153035866433257532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 9297978762848117375020) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 9372081023002843512934) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 1153022669609173012) (lf 16980484325) (lf 16980484325))) (node (node (lf 1215980696489771014) (lf 927836090298646572) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030833297) (lf 8043708256622689763380) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945487) (lf 1022413882503069718) (lf 122609573945487) (lf 122609573945487)) (node (lf 16443547829) (lf 1153024869437767712) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 112156629106693) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 8855464076158700388406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1022421580829409328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249042672) (lf 990896383437815856) (lf 17249042672) (lf 17249042672))) (node (node (lf 999903581619568790) (lf 126450683084807) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228358201) (lf 1026933972792016974) (lf 4228358201) (lf 4228358201)) (node (lf 66527500755045) (lf 140752723771472) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 1153035866567475262) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3391851) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9298086849239174463532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 1974511) (lf 972874286601994262) (lf 1974511) (lf 1974511))) (node (node (lf 3288473613) (lf 819754097288069172) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834773) (lf 1035926877187604532) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192781) (lf 1022421579353014298) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528440295481) (lf 990888686051000356) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111123) (lf 1135019265344110668) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974313) (lf 8412643151291691417676) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376087631) (lf 124809066774584) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 990895284463042616) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 119854821277786) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388489) (lf 140754334580840) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 8191291226307494019142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3506547) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 1026915281094344748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 1022418280012775438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347153) (lf 1153018271965249562) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812111379) (lf 98964972961844) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1144013269855305780) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569923) (lf 124809335013408) (lf 14698569923) (lf 14698569923)) (node (lf 141304224719037) (lf 972886382169604132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607393) (lf 1135020364117164037) (lf 14832607393) (lf 14832607393)) (node (lf 4228210715) (lf 112158239883340) (lf 4228210715) (lf 4228210715)) (node (lf 843875) (lf 140752723607612) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 1044956072177893432) (lf 3293461) (lf 3293461))) (node (node (lf 8412490009117514285188) (lf 1135039056553410672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 1144034160576233562) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 1044953870201847820) (lf 811051) (lf 811051)) (node (lf 3391821) (lf 1153049061915164752) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8855247897879028072492) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 9371981942711529554020) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 140751985033230) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176328683662) (lf 819754096281436212) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806791) (lf 1022424877485293588) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007251) (lf 990888685782564896) (lf 2007251) (lf 2007251))) (node (node (lf 12282175639) (lf 1035927978913873974) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 8486484158687564480566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564262040) (lf 1022421580158320678) (lf 14564262040) (lf 14564262040)) (node (lf 141304358756543) (lf 140751985229862) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403111055) (lf 119855828107354) (lf 10403111055) (lf 10403111055)) (node (lf 16980091061) (lf 8486484171881704013902) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 124809066889286) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 140751985410108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 918828888426643500) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 1144052852273938552) (lf 5167996995) (lf 5167996995)) (node (lf 16980484269) (lf 972891878654083092) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187983) (lf 1026915281966759980) (lf 1187983) (lf 1187983)) (node (lf 434227) (lf 8855364995867386429492) (lf 434227) (lf 434227)) (node (lf 122609439662223) (lf 1022425977131155478) (lf 122609439662223) (lf 122609439662223)) (node (lf 991351) (lf 1153030366995988512) (lf 991351) (lf 991351))) (node (node (lf 12416458905) (lf 1026932871938015237) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8855473083357955145782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766861) (lf 124809335144496) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 990906279042613296) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 9060679776) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 1035941172046774350) (lf 4228325409) (lf 4228325409)) (node (lf 66527500754985) (lf 124809469689950) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 140751985426494) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 8855419034664868462636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 124809066414092) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 990896381692985366) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 1144013269855109172) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 124809066528794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 206716307046456) (lf 7231952429390097743908) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 12684894363) (lf 1144026464598868044) (lf 12684894363) (lf 12684894363)) (node (lf 101717040857240) (lf 9298086866831360507980) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202699612367) (lf 1044959920468590648) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 990896383974686776) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 1144039658134208519) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 8855464095949909688410) (lf 14161584323) (lf 14161584323)) (node (lf 8855486620552901755048) (lf 972867688861040652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 1044953874094161990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384601) (lf 3408249) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 1035922480349102124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1022425976594284558) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314353) (lf 1153025968546758682) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 918834385984782390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2785300) (lf 140754333990944) (lf 2785300) (lf 2785300)) (node (lf 9445872513900345131228) (lf 120960775913508) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832607373) (lf 1144027563506122757) (lf 14832607373) (lf 14832607373)) (node (lf 1414164371881672730) (lf 8855464088253328293964) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 7674701321951836094524) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 138547391594616) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 125352379449440) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941731) (lf 1153002877996924942) (lf 1941731) (lf 1941731)) (node (lf 3359055) (lf 1044957173837004894) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 7527091331768779194412) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1135032458745413732) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 972859992816402452) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 8043699249423435006004) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 124809334915092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 7674674284960909033504) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1135007170581987382) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 9371927874227233570870) (lf 105015777091751) (lf 105015777091751)) (node (lf 190221619118106) (lf 124809066627110) (lf 190221619118106) (lf 190221619118106)) (node (lf 9445881521099197104318) (lf 972878686393401392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966546575) (lf 1135026961925505114) (lf 14966546575) (lf 14966546575)) (node (lf 516151) (lf 9371927887421373104206) (lf 516151) (lf 516151)) (node (lf 135805324288167) (lf 140752723689542) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309863) (lf 1153043563014766652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3539301) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 918828890037256236) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 1022401787203895308) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 1044953870738718740) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892706443) (lf 1080958477629521964) (lf 13892706443) (lf 13892706443)) (node (lf 417811) (lf 981883681256456244) (lf 417811) (lf 417811)) (node (lf 8781587041621250719886) (lf 1044959918186889238) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800631) (lf 120960775880736) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107127827) (lf 1035940073541779532) (lf 6107127827) (lf 6107127827)) (node (lf 66524279136309) (lf 1080963974181027894) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944780) (lf 140752723509296) (lf 138553297944780) (lf 138553297944780)) (node (lf 3416479) (lf 140751985311792) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 139647037456480) (lf 1319065) (lf 1319065)) (node (lf 4094042145) (lf 9298239990318203011150) (lf 4094042145) (lf 4094042145)) (node (lf 66527500738633) (lf 17181925592) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 972886384317087812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 1026915279752134700) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 140752723214348) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1153035863883120662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 98964972765236) (lf 11879456909) (lf 11879456909)) (node (lf 11363464594523139899412) (lf 9371972909123995729972) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 132505178595529) (lf 1022418281220735008) (lf 132505178595529) (lf 132505178595529)) (node (lf 2072701) (lf 7010609514903689986084) (lf 2072701) (lf 2072701))) (node (node (lf 12684845197) (lf 113258758144078) (lf 12684845197) (lf 12684845197)) (node (lf 4228358195) (lf 8486484170782192386124) (lf 4228358195) (lf 4228358195)) (node (lf 139652943790286) (lf 1022424880169648188) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211535) (lf 1153030368606601272) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1080990363466727526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 972880883000770572) (lf 909421) (lf 909421)) (node (lf 3359043) (lf 120960776274000) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 9298239971626505338924) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 1022439170734014478) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014896) (lf 1044953871141371930) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 918834387595395126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986733127) (lf 1022420480512458788) (lf 7986733127) (lf 7986733127)) (node (lf 9335178535360133824700) (lf 1153049058962374692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282853200012) (lf 119853210615813) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 499765) (lf 8855473095452583051340) (lf 499765) (lf 499765)) (node (lf 59930430971941) (lf 1022439173955239998) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195163) (lf 1153025970828460092) (lf 3195163) (lf 3195163))) (node (node (lf 88859811120682653817520134) (lf 139647037456504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 126451891093600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 6715425585324827770924) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 1144046255204073568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 1153025967741452302) (lf 1859755) (lf 1859755))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 7527091336166825705524) (lf 12819161231) (lf 12819161231)) (node (lf 8707800064226900869260) (lf 1022405086275698708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 6789149504627947126816) (lf 974947) (lf 974947))) (node (node (lf 3556974613) (lf 981884783251111990) (lf 3556974613) (lf 3556974613)) (node (lf 65425170178103) (lf 8412643139197063512118) (lf 65425170178103) (lf 65425170178103)) (node (lf 188024407769110) (lf 124809335046180) (lf 188024407769110) (lf 188024407769110)) (node (lf 1720444884563509310) (lf 7010609516003201613862) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595739) (lf 1026940570868416602) (lf 14966595739) (lf 14966595739)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 128108474179749) (lf 1022431477776384068) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 972886383780216892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 8486322023603420708908) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 9372026979807314968678) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 972874286467776532) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758734477) (lf 819749699241558060) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 918833288083767348) (lf 16174686381) (lf 16174686381)) (node (lf 122609573945543) (lf 1022405086409916438) (lf 122609573945543) (lf 122609573945543)) (node (lf 9224480056518695862450) (lf 7674692299359418548256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 927853682484691020) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 1135007169977778230) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 140754334040102) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249059068) (lf 990895283926171696) (lf 17249059068) (lf 17249059068))) (node (node (lf 14966841487) (lf 125351037239301) (lf 14966841487) (lf 14966841487)) (node (lf 17114325175) (lf 1144027563506270286) (lf 17114325175) (lf 17114325175)) (node (lf 9076870067985174806694) (lf 1022439175163199568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506477) (lf 1153030369009254462) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8412643133699505373228) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 1153009475603660822) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 1144008872278605868) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 9298140896832749518900) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 1022413882771505178) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783927) (lf 1153012775078117412) (lf 17114783927) (lf 17114783927))) (node (node (lf 1794203) (lf 112159246712908) (lf 1794203) (lf 1794203)) (node (lf 66524279119913) (lf 9372080996614564446262) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338127) (lf 1022424879901212728) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 7231970454783723536440) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969377509408) (lf 1026940568519573594) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 128108608659657) (lf 140752723886174) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440955) (lf 140751985475652) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3391859) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 1144008871808598060) (lf 130304812916909) (lf 130304812916909)) (node (lf 12248998395249496195084) (lf 1022407284896333838) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312604388730732592) (lf 1153049058022850582) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850316) (lf 1080962875541815348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 9298239976024551850036) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823360118928) (lf 1022431475360464928) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 208915598770236) (lf 1153025969217847332) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14832378005) (lf 1080977169327194190) (lf 14832378005) (lf 14832378005)) (node (lf 4093992987) (lf 1026932871938179148) (lf 4093992987) (lf 4093992987)) (node (lf 193520556703776) (lf 124809335242812) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195157) (lf 999917876880851000) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 1144040758115811430) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9298239996915272777818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 972891878117212172) (lf 909387) (lf 909387)) (node (lf 3293511) (lf 140752254009424) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 810742497369554988) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 8855473108646722584676) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1071953479747289230) (lf 8412535051706494795828) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 6936768493214165762080) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 1026920779524898870) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 9371873831031705026614) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777816) (lf 1022413883576811558) (lf 1777816) (lf 1777816)) (node (lf 141304358953183) (lf 8191291208715307974694) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819112079) (lf 1080983766396960858) (lf 12819112079) (lf 12819112079)) (node (lf 68723570810925) (lf 9372081008709192351820) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 1044959921273897028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 120960776110140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 9371765739143089799212) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 1135039055815180400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676941) (lf 7010609506107596963860) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593089371192508422) (lf 981879285827190828) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961228892078224) (lf 927840485727911988) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609439695047) (lf 1022418280549646358) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 7674701306558673305632) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 112159112298572) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 1026920778652483638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1022424879364341808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 1153025970023153712) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619568782) (lf 126452897726560) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4228358193) (lf 9298185947122674466894) (lf 4228358193) (lf 4228358193)) (node (lf 66528037642343) (lf 140754334384208) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 120960776126526) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 9371873825534146887724) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 1022425976460066828) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 1153018271696814102) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 918833285130780677) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 1080962874132398132) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1022424877887946778) (lf 53331750395921) (lf 53331750395921)) (node (lf 206716307161192) (lf 8560081973902582349860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698111115) (lf 1144026463994478597) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974297) (lf 8486430127586663841868) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604059) (lf 120958627897400) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 1153024871048380472) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1135032459483644004) (lf 1351717) (lf 1351717)) (node (lf 11880144576919061954627) (lf 1135026961187078234) (lf 11880144576919061954627) (lf 11880144576919061954627)) (node (lf 132506789388457) (lf 1152999579327774732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 1153035867104346182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3539315) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 9298185928430976794668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531337228) (lf 1022420479036063758) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419347121) (lf 7010609509406131847194) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 98964099989511) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 9372080995515052818484) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1022439171941974048) (lf 14698569875) (lf 14698569875)) (node (lf 141304224653533) (lf 1153030367264423972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684796045) (lf 1135020364721520718) (lf 12684796045) (lf 12684796045)) (node (lf 3422904347) (lf 1135019264605683788) (lf 3422904347) (lf 3422904347)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 140752253812792) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 1144046255204073477) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 9372081016405773746266) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 140751985016844) (lf 614443) (lf 614443)) (node (lf 3440973) (lf 122060556402782) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 810742498980167724) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1080989262948466788) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 140752253468686) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9297978767246163886132) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1022425976996937748) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 1153018272367902752) (lf 2007219) (lf 2007219))) (node (node (lf 12282159251) (lf 1080963975053443126) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 8855419040162426601526) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1022424878693253158) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 140752253665318) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819062935) (lf 1135026961187028997) (lf 12819062935) (lf 12819062935)) (node (lf 16980091053) (lf 8855419053356566134862) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563847118798918) (lf 124809335324742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 999920076172542012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 368683) (lf 8412634126500250615852) (lf 368683) (lf 368683)) (node (lf 6107537483) (lf 1022395190134030348) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 990906277163565076) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892722831) (lf 1035922481221517356) (lf 13892722831) (lf 13892722831)) (node (lf 3557187619) (lf 927840487338524724) (lf 3557187619) (lf 3557187619)) (node (lf 131406606491791) (lf 1022431474689376278) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147447) (lf 972891879459389472) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 1026932874152804428) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 1035927977907241014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1022439173015715888) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1153035865627951152) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 138547525812320) (lf 6509830169) (lf 6509830169)) (node (lf 4228259873) (lf 9298194954321929224270) (lf 4228259873) (lf 4228259873)) (node (lf 66528037642341) (lf 127558584303720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506485) (lf 999920076306759742) (lf 3506485) (lf 3506485)))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 981879284820557868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8043708269824413548682) (lf 124809334849548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2089199) (lf 1153025968278323222) (lf 2089199) (lf 2089199))) (node (node (lf 9731956877) (lf 927840488345157684) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 8486529193584326639668) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858317001) (lf 1022407286104293408) (lf 114912858317001) (lf 114912858317001)) (node (lf 2072827) (lf 990893084097576996) (lf 2072827) (lf 2072827))) (node (node (lf 14832378011) (lf 981897977390645326) (lf 14832378011) (lf 14832378011)) (node (lf 833265998702641304) (lf 9371873843126332932172) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967070927) (lf 140749837197368) (lf 14967070927) (lf 14967070927)) (node (lf 3260685) (lf 1153025970560024632) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1026940569861783642) (lf 13624729795) (lf 13624729795)) (node (lf 1049465172316979368) (lf 1153018271025725452) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506497) (lf 140751985492038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1646745) (lf 3424633) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 9298194935630231552044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 1022431474152505358) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 1153029267081691162) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 1144013269854748677) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8412634131997808754742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 22817570836) (lf 1022408385884373028) (lf 22817570836) (lf 22817570836)) (node (lf 9445872513900345131196) (lf 1044953871812460580) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846764701211852940) (lf 1144027563976278094) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1414163271698956314) (lf 1026932873280389196) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1859779) (lf 118760007295038) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 972881985733640252) (lf 3293463) (lf 3293463))) (node (node (lf 56628540137507) (lf 138547525812344) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 1135032458745249888) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 1153003977508569102) (lf 2056429) (lf 2056429)) (node (lf 3408207) (lf 140752388292702) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 7600878308063751618604) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1144039658134372452) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1153003977911222292) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3539327) (lf 11610988683) (lf 11610988683)) (node (lf 7583703057) (lf 918833286473154612) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 1022439171136667668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056419) (lf 972878685319659552) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 1135007170716205110) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 1026920777310273590) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 124809335062566) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 9408965512754617893054) (lf 8560118009296671146032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841499) (lf 1144034160575987717) (lf 14966841499) (lf 14966841499)) (node (lf 1040447) (lf 1026933971449806926) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394310) (lf 140754334302278) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 1153049060572987452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 9298077842039919706156) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 1022405085738827788) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 140751985082388) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695887) (lf 94566926450732) (lf 1695887) (lf 1695887)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297806) (lf 140752723296278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974951) (lf 999917875270238240) (lf 974951) (lf 974951))) (node (node (lf 6107127819) (lf 1080976069681348684) (lf 6107127819) (lf 6107127819)) (node (lf 8120639543) (lf 9298239977124063477814) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 140754334122032) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 999920075367235632) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 1035953267547095140) (lf 1319057) (lf 1319057)) (node (lf 3825606689) (lf 9372026966613175435342) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642313) (lf 127558584336488) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 972891881875308612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1035922479141093420) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 140754333827084) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 999917874599149590) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 98965106982964) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 8855473082258443518004) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 1022420480244023328) (lf 132505178579145) (lf 132505178579145)) (node (lf 25502392428) (lf 7674692301558441803812) (lf 25502392428) (lf 25502392428))) (node (node (lf 14832328845) (lf 1026933973664432206) (lf 14832328845) (lf 14832328845)) (node (lf 4228358187) (lf 8855419052257054507084) (lf 4228358187) (lf 4228358187)) (node (lf 53332689952801) (lf 1022425979681292348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 972891881070002232) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499043) (lf 126452763656294) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167947843) (lf 1035947769116541018) (lf 5167947843) (lf 5167947843)) (node (lf 893027) (lf 1153024868095590412) (lf 893027) (lf 893027)) (node (lf 3260741) (lf 999917878491463760) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 11879637135) (lf 9372026947921477763116) (lf 11879637135) (lf 11879637135)) (node (lf 121509793800333) (lf 1044959917650018318) (lf 121509793800333) (lf 121509793800333)) (node (lf 8892402629997261095088) (lf 140751985131546) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161240211) (lf 918834388467810358) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9298077847537477845046) (lf 1499191) (lf 1499191)) (node (lf 6375923735) (lf 1022421580024102948) (lf 6375923735) (lf 6375923735)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087))) (node (node (lf 990895282450497676) (lf 119855693693018) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 499757) (lf 1035940072535146572) (lf 499757) (lf 499757)) (node (lf 57731139018789) (lf 1044959920871243838) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 7674728343549600366652) (lf 3277083) (lf 3277083))) (node (node (lf 10847144912192706764806) (lf 1144052852273938437) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127007486189767) (lf 1135033558256894048) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 7010609502809062080526) (lf 2056431) (lf 2056431)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p39356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18143508530a22f0fec2cb51158ba6444e117835aa22318e4320910f852a081c570510d89b212f2885c4450905442626291078b5219ea426c6270e551dee440877a8e971d2c02e47f7909a22243fb5105822a01ea3a1c7430f3d440e314867aa20318f4381485190a217c287fc6490e2d43f6315844f21b11cf639e8886a1f7132433150f98c3e427a87bc8850e86206428c50f588961832879c44521e302fc25f50ef8c6e029c13950ed912a2062875c6450e1143a6324871ca1cf221c44487d2a1cb29cc3fa482f8d7a1c1a39fc73f105d438e2f086dea1c314ec24450df8c42143e86687028a17142c03b850ea1bb20643a188570cc5436e3cf8256a1b3192c30650d788a2113401750d58dbe434e84a90d18d721904382459b8ada166a867c61f0dd1433684a86e4a1971c8438c50c9874e1c62863d0150e0543163a1884b0be1430e2f88885112a212a860c62b054e09ba410c73f104142fe30f90bd8aa242ee36f88850e862064824481b9112206a225c44b088e00ba85cc70309cf139c40d50b781260f6c07f802ea16b0a7433050b38b561662858d093113142be2bb8579005d42b635d85530e0542ae44690a990be1fc2853c661214b221c44488588e631cc43ad80aea147402c42b50a1912a215a84fc8930e86221436f509d8c7a1c1284dc29d0cc542662b986a90c5a162a84bc0a704e142568408892a12721e4421435586aa17c2848c3fb0b352056422885f1029423e2f8881f10be2142846c0a704e9422e15c8370a113131432f50878a3211ac842c819112a1faa841c81921032254442507f81e2043a83ec653209d1d2e42a874aa0f70b1c35380fb066141e61e88404a0ef00f411081c503dd0bf618f835085e70bcc34b82fca0eb220c3c140f581ee03d43535073857e0cc2801c6c9200541c601d813100f541be0e281eca0db01441eb8445080541ae111822104dd419e25783d70805102683390690812101c25383d1090541a620d841d0905419e2579000a0b708ec82d5065809e089403d5063847618dc830c4490c19417e20e84a709d1417633984eaa0b7194c147505980a2108403d505784ca0aba829c15102aa0bea3c7c8830f1d412e027904aa09f088402781c50411412e104801700f5411e40c90438e861b9e44286e6a0831b5c31686a90ded40e6215807aa06740cc37388850e861f0c43283710bda1a32819c5df0bc61a341b8902590d221e43e3502380de1432803c7f30be21cfc42950058cb2130a7cbc14d029e00ba701c8950f852ece81a856094e7225441344e78e7a225a271c4e300e6139a4eec4c7086611aa4edd0050a651f6611d80bf05211f162b5861d204514a66138529110a221c3a1873d0fea206444988290a921f145be87d917ba412482789dd17651f6636d853713b51f1682585490f8a14645ee814713ba2ecc32284c70e121594250839b036a02ac0d747c5886e10cc5ee8bb3028e2772294c529205a3092294cc270a521b5c31a83970f8a1aa460787d90e561bea3ecc53b0fb22df440c83e50e86201427947c58a520e5c31a86d70e561bda294ca73200e30948128743104e201461385490f8a2f7429c81470dae380c2ab8bb30a5214c4224902116f914a636b85391c0614a42b084c5098e2df431984831ca70f742794e038a5e11242278b7d20422eca4edc147208e1524820852e8f8b29cc8038c25184e1f143ec823710421cfc3e5881b0e7a225c1bf90428b1315cc2c447c5984e29cc8038c252072225c39e881b0f8a151481989db046e414c1bf839b1f2e0dc41ba8193034e069415c82bd027e3aac7018e530a32031408f8113087a02bc82ac77310e21d7a829cc27073e1cac7dc503994e60dfc2a2903910421cfc3e5823720870e7c821504d839e0a5c1295045852e095a819c37b072a2b7c11b839f056a0dc43e287cb0e7a1cfc44b882120661c22803c621204a1d0c4429006a04b309c40c8893204a412c2a49045184a1ca41c68f9c93bb412c2a489dd0d761c0c81b863917ba1b6c22780bf0a6612fc26184ed083a101a822cc27209a4112828c39f0e11413635d904ca09f04ec0a3851b17b941368258707073602fc81b8bdd0db6051c22781af02da14ba825c53f208e40e45ee5049887a1462823c53f0aae41165d9903f8d7640fa821c3710d1240ee2a48706a04b1f0c613903b06f60e5456f8237073e409281dcc2710321f6436b8893109640ec5ee8147208a1bf434a90430a7e14b2822d03d16fa188c36b85f90c5a14bc60785570ad62ecc11b8645086617c2821c6d70d2a14c4820cc23089e1ac45d9903f8c8a1c0a81ec6d70c66112437e86950a6140ee4498819184e151481ccc230d6240de38190338bce14623ecc53917ba151481947418e821f6281ad00b104d40ce29c853b17ba2df4818c4370a3140be37285e306e140b61c086e2a05718841c786e0a053225c813c8890f89409615a8370a047075c2c25021898e158280fc375203b178c370501b884e176280cc81910361d0c39e8885112e405e36f85dd0e0540562f8889706ab2224426435386aa01d41a9501385720dda808c6b5201f0d14369500d8fa2402e44a8892a0131884803c38d0dc9401627684ef005d400e2ba8653040e169a800c3d708153ffe363871e9ffb151c21983fb0939174e0378075055d17462e880790ba5) (ReplayFast.packedGroup 6 0x447c44347438e861f0a373c6190dcd460e30c86e0a3031ed48bfc85f0f4945f619c82f2a277153c28d50818dc2420489d47fb90be1fea821d0430f85434e86986e0a2f70ad416c5179913e43428bbc2d9107320e442f87b4a2eb08dc1bf8edea2e700e401e82a7047609c28b8c83710f21e8a8b7c2b306760c4a812d0250d1945b60eb8cfca2d70834691515380ba454c04e51698c921c628b3c6470b41459670187d09033206444a88270ac1458e84284649087210c43c87f8a2c3217c41c473180861cc2058c0430161457e32085968e9321c43a4805ca27f44fc02e514180ba45040ec515d8c3215ac17c82f7039e0dec2c1915b8dc2456641b88791115455e096807a8edf22043b75155908a207a070c13501c1219e44488670d1937360dd8dcd0ee51d9e4418766a2a7367c3a351518a82153c2a68ba6a29f154c5c850758a8e2e723a9d0750ea5453620384c2a297012c027828ea2930ad415c8a968f7f21e43df486990f221a434647b191121ec28a3c7810eb722043ad4dcd90e21e1240ac6bf0a0220542cb4d9f91061d4a070c0e100f5349e6e68d270b2a367a8a2c0e300f5450e02e81db22831e3c3a3513f8e9221c4400513d855a01ea898c04b05291e464388790a257274c4eb807aa24f036c03d500da01a0f02892c13900f54476153910f8c9a0a42863c1210a0942868718518a0271b6c297852d0c02449a7e0d1190a62183427784ed047e29ce11e802e90971f343ed882290271b64362864f0e311fde1d1882e8ddf29cc40c466f846e08e40ec45278a8a4142234c87910250ffe307852715d6189c319863515ca2a9c50b83ff158a11a42f38433156e19bc29f855515a22bb426686ef112a215c84d44698a4e2bac31a8a17046e18b456d856b0c662a9c3138ae50c1e1fdc55b863f099217c4425889510661fac42b866307ca161412684688fef0ffc562852715d618d450b82370c5a2b6c2b5862715ca183c337853f0aaa2bb431e90c68cdf149c5758633154e18b456d83e507fe2b142938aeb0c6618b433785f90bee23b429c852b09da0fcc7e443ff8a4e2bac3198aa7086e18d450b82370c5a2b6c2b5862715ca183c8878aed07fe1fdc55b863f099217c432f90a110951fde307852715d6189c572862d15b615ac31a8a17046e18cc5538437221e2bb42ad901287ff404c29f852715d618cc55384370c6a285c11b862d15b615ac3138ae50cde183c2fa85f311da16a42d58ae10d8a16842cf907707ee1fdc55b84a707fe100456883ef099a3f042bf8ef28fef18fc26485f10fee1272809c52715d618cc55384370c6a285c11b862d15b615ac3138ae50cde183c2fb85f3221e2bb438b90130d8a1f24570885f0c762142887c63d0a9e431e35d90c6a027149c5758635142e08dc33785f70be61c7438b839b0d8e2a5415c87f186fe0dc2378c7db0f99149e29386f115da1fc44428895103215648878ac48de3149c29f86f1142e18ac572860f0c7a1aec84f870291270e0437045278de2285c8098aed0fe2221444a88930a4e447456291250d120e041cf9130a24b18ac572863d224944763158ae50c7a39de2a790508a4f1bc450b862b15ca404c5768637154e1fc4442889511262064445887910d218f4318866f0a4e2b1421b854f0a31149e56d856b154e23b427683f30d760f94382868d1f920dac2938e76a0270e04809484590be2112809c66f0bee17cc38b86c7152a0ae4357871d073640ca378c60f070e410c1c387c30de22b148098aed112644742ab912b215a2ada88ec6f1158a0e1c3e1901315da2b4433785492223142c7fb508b8746422a809c2370ab2404c88e8a948de320643e18237070e19bc2fb85f30de22bb4887871d223a0e6c8458a94a21f156c859cad1156e1c0621e86e48de308dc2fd86f107360e8c54a87010c8a444405f8ab68e03212c1cd8893107e183c2fd85f3221e2a9c317862915b62b942b585f1087a2adc05f9051052a1c040fa820721662b82887c60f0bf617cc21b90bf0be22adc2b680bf221d1bc611b83870f860dc434488930a9e1c1a377c89320a119be3378635142e189c572862d0c661bc4377837f15b62a9c1f288ed1f060fd42118f8b099a2b42337c66f15d544ee44987c322731c1489bc68906e144ae3228557156d19be3378aed0fe2222c43c8809225618f457286290c4a2a9c56d913587ca13ca895c885112a224c3378aed0d7644961cf87048cdf19bc8928aea8cdf19bc8958ac4a26720a42b151318bf217dc299813b0fe244be1b9912d9c062212895c60f0bf617dc2f98559223a2a543f8888d110a217c44a884510ba1f0c1c090130bd217b411b8a170c6218ac1d58adb15ca1c7c35786c515c242cc2d581f52253198414b828ca0270ae42fc85f70be6404c1b8813b073614cc893c69b0e3d44762fb85f3223919be3378ad0a23b0ea47ff4edf873a422a337d1250cde2a9c314872c8fe3183c36f46e58a821462337d12515d6145c30785fb0be61cb41c0866d0cde18ac31286e5142e0e64446885f0fe2449c1d58291051a02fc83b8ab7223a27741268edea24f116429e8f26a24b1c8431986350dde1bc45688ae5154e285c1bf84cd053a3e2c793912381ca13ac890c079055d447e4448828a23b132c2638ae50c522a9a3fac8950fe942462b69090a2371ae43208702a233)) (q (ReplayFast.packedGroup 6 0x498e0eb82d8a4c318643108a6aa4bf0f942c2525d83d20bea92dcaa5098e2ad292cd0d70c1946e635691b8a4af1b7c84a8706a4ab1ab42c452538bd61462928c089005d493e30f9046a49b07a42c5524b8ada1b044345249906e1b4a923c7490ebd491603c924380ea1452920c60b04e548fe15c8372a47b1ee4346523b8b52162a91cc13506b148de2b1873f10f948d603784eaa4671d9c3a2523183d218c42c7522f8892482a916c635072e1bf2915c37f046e0dd2914c8370f8d489e19c86d2a44b1aec38390350ac5488e22485370a611f0e37187c30ac50b2e404883710d213d416586d2a443106410f913fa27e134a90fc821113a1c1a90ec6190dbd486e29d86fca4331bbc8d552178d7648569068562a4270f541f652118d8a193c38b520b8c6e029c2445019a142406428c88972415483e11a8378a41b20a4413873d2016405a81bd00b206d482e2f38702a4130fdc280520787ca186c902c4f3101620148b087e50b021404901c5a924030fdc2cf51ff9042146a8fec6530b3d47ee406888ea3f30d4c8fbc3451ed547d61e88402a3e7468426391f1a22e223a897d12f0dc147be30d91ed87ca13cc23290a91015470e35a91c30a320fdc40e91df0b3d47ae32786c5083e47a6216859ea3cf193c36285a70b3e089c2ed4eb59d763ad424b8df8a3cb206c28c51e38c5a1aa437a51e190d61b3c407c80f10e5477e41b91dd8b521b3a8edc867112d476641087dca35b18b48d651d787ca46ea8eac73d10e9474e09c8514a3a308cc2ea51cf8b5a1b428e6c2330bb144ce8509132a39720dc40e51c9a14221d436951c78e8e1e740fc51c585220a4c1208208a38714648e0c50108d220728dfc2130e9146f62d68fc18c363f028ddd057206146e60f482f4a36f225c8dac81b206146ce31086e0a363087c108885ca35f14dc24150a190361cf485051ad8d5216228d5c4370dc946a632b871c8ddf1bbc2b151a78b02469627991a3901a20ea8d0c61f0dbd464684186e290bf131c42f515f8c3e40c484186dea2a71fec40f514d8a7618cc37d51178e7e1582865c6330a761bd2864c22903e5423611885d4a0af13cc7fec80910393f061f2858093b7195438b47f98ff2225623485008977180425d488987a2101a441c8210a3122062d686ce90f31cbc39d48778062454a438c6db1f8121be00d914c902b15b440a486d8db6276a435c6bf222d1026028840890cb1544824485f8c863ff242ec56d2321215636c90c890a715b48af40e1845e0382337c0350cdd0bf609682fc90a318dc846483f8db2432a41ac0dd20ad16062b58580821300cc08445978ada165a0edc03503b5077601a81dc83b300d40ec43e7806e0f9a04cc0310131026e018809a813b00c404e4113808a044a056c043015902be02180ae8167010c05941fb808e07ea0fec04703f907e602381f883ff011c0ff43fd80920ff22ccc56d0b311e8644487a08fdb22243f648079112201a418c88910691e2644a8788879f22541e7474d912a1d32407c895107d1f9644a880e8f7722543dd473790aa1cda3efc8550fbd1e4e42a87928eaf21543ab476190aa1d8239ac8710e691e6e438879a8ee721c43b9476990e21da23edc8710fc91ee63ed87b88f531f6c3d448179062205a406c83110191fce41887f2909f217c428484990be21720e1c879038520de43c88768f6721e43d9480990f22022401c879106d1f3e3e788028fd31f3c3f44825904a21223d6c8250f591e76412879c8f2b20943ca473391061cca3bec8830ef91cbe440872e8f2f22043cb468d90de1a323eec86d0d191e2e435868c8f13219434645f190a617c23a7c84f0be10f3e3ee83ce83871e2c0e1474d8f12070a02ec74f00b91d1e3a6805c8e8b1d1c02e473b8e8a0172008c73b00211cde39b80108e731ce400847358e6a0042399c7330021467e1f2861b08da025c13a81cf0b09160e2b585828b0b15ac2c251698db245a28b3c57522cd461e26c9186a23f18a488f511d84764472874c6d921d143fe36c90fea0ff00ec83f507980a241e2856c6452159419e0289066a0df08848374209809e0822203c051080d102e028840a880b0144202440380a2100a800c05120011c6e36c871a8e331b6438c471d8db21c7238bc6d90e2d1c7e36c871e9fff1b647ff41ed807a07b2297c6db0a5d14b636d852c8a671b6c299452b8db614aa298c6db0a6140f629a903c8df31b5c37c41cd8af207322d3c5750b4d04660268118815300e4054410f8076043a2c5c5730b1516962ba85a48b4715d42d145a18aea16822cfc5750b3d07ae01e81ea83e700f40f941ef807a07ba0f8c03d03e10fbe01f83ee87db00fc1f643f3807e0fca1f8c03f07e10fd601f83f48b1b15cc2c6458f8ae6163a37ec6d70df91bee36b86fa8def1b5c37b46f58dae1bd28c2c03d230945ce3159172a2331b6c88c472f8e5e00428cec08f0c19466e203857707b21a9a8ccc6a70202465e3038605012a42ba756cead1e9e0efc79451958056008c22b519387b6115c01184f0a32319042cc518f8c3a075c129518d8866131c250518ba31a462a8a6c02708a245328c6c54b0a8a2e6a8c5cba50aa22f3a8c4c13906a1461e3258445097d4616031801f03dd45e6026804f066d447e32584d90d011f363e687db22f1221e80588328f4b217c3d282528f87) (q (ReplayFast.packedGroup 6 0x1c5439553dd868a2a829edc5730af208b40f751a78c360f948d353d98a82146a9ebc5730aee0fc2948c575252111e623c83ef88460fba9eac6990d460e9419853d39a16328416a8d54a7a335541df8d38a79f33ec2bf8d46a79b33b46a883bf1a69053e06f84e4829b053c0a690aea79708ac0f7514f8dfe45448a753c999e635641df8d3ca78f0cdc0d18294a78b0a9c33e50ff8e4243fa9e1c42b0cee4f0607284e8a77f0e5c9dec6a90df94eee32a855b1ffd45961ce917522ca0f129d7c63d0d621c12926c6ad249937de02293af1bed4ee62f985fb05214ede83b81c5276b18c42c453b3825e04629d8c3d107e14ebe0248e0b1c2a4eb609793ab883e14429d4c44f097d4e9e0958118a74b1e0c3b38108a7470894104507f825241fa0e2c1c503d54e860f79077045a16829cfc58f045a16229cec62f07d6163a9cdc63704e94e6606e80e5090d4c5635893150ac519c6338866b0c194e5e026804b03654e561d0882f067e4e4e9248898a69f0f949a75391846604d41ad538f8d7a1c1298bd31710e54e36224852aa7171d843bf538990e61b4a9c3c3bb0da54e1635d9018a49f493c8184685876a1b4a341c6850be61a0a435c56d10d54e0e40c9048a7031ad49bfc6df26fb4754367537ba6be197a8f0c63f0ada16bc8f053798b6e1b3a9bbc3dd0b014dd644c88370d9d4dce805911aa6e31bc444f8704a6df1c8437b53278c3a0d140eb9326a6db4c8c2c1536b8b5618ec85a5369a6461b3a9b3c6cf101e165a9b2c2c301ea0bea9b1c7050bd20dc29b0c6d126bf20dc42d535d853a094a8bdc34522f542d630b90b4a6b717b41b78866a6b31714323867aa6af213c3c55355868a0ad443388750da148f696182b324794d4e8b0881ea6a34d34236534f8b0211949a6c7f310754d2e11681f2a693109c1fa53478c7a0e7c969534587ba11929a1d04720914d061fd8814a67f1314333533d867e0e748ba933ba2ca0f0299cc6d90d8e4cde15f86a6a66b1fcc4305333846e0dc2998c5a9052e1982997c63d0d6216dc8518704a65b1a7417a531ba636226a995c1e90c6209ba418c83110b14b069608898a65316dc993c58326461b42992c5b70b014c8e4188874a4ef458493b5321a0161c1298fc2c302160bda98ec5ab0b014c6e4248660a63304448395317a0161c0a98ad0350e054c4e0e7826ea49b18c492650a3a146197a945c52917f541b6203840320da4a2a988c4450cb24bf2985c65305191236985873a890b17cc3008486890312342fc848488ef120423b860ca61f16540fd530d825a08941918356a6171dbc08953098bf6182c24447798d5a163a260c7e90ef112ee25d84c0a60f193c38f47ad8e8e1eb415045b18426011c01a81c10b6207ec3cb878d0e7616e40ed52e7a5ce1e32982c07925414c0e07284eaa603037c274522f8a6e48ba97fc5f30c02122297ec63724c94bee09b8512a3530eac8d452f99c724bde07692d8a2871f441e145b1806a16c42d59142a5eb01e403884e88e63021439850a78c26429a979c4130e914bc630992ef87161b82976c6c90ca6081c2d052eb8bf2182c137447d8c6a11ce35586fc866b11cc23e860c865b0cd434e832ca5d3196425f52e78f2e07ea834c0d720d103f607e86a6839307240f743278212002c04c431b864e0c6c35352e58b0e0fc2971cd9f0f314b863cb878c8edb1e543b652df861207040fe52db80fe4b6a96ecd9f0eb94b6e057875d1b3e026a96cc081013205043bd8750a273402c7019138a5af1f4c3e89027201644e296ac6a30d320cca969d2d1109e1f2444d9138a5a31a1c34592cf8e0a40a41b852cd889e155c29952cb845207ba853d0a70dbd4b2617b92c785f64b1611581eca5870acc19d82d894330dfc50c5069811202a2142c2850d971b5c36c8726850b13643258629088a1b2c25f906905094b0641b86d0a57f13c435352bd8d6a150428052bb9f223e242af8ea8a573177438252b78da64aa63c48872a53b1b0c819c2b920654a568ac85808d97136432586290d9619fc38a9069088a4a7436b87268d97111431484d90c9608cc0d384bd08421b2c26c84450c96069c25e84210e2a18a420085c525524a5295ac0ef02254ace09882e706b54ac604280aea55b1dcc0894e25806600dc01a8e24a0d3111426c864b0aea15cc83482330bae1084956506989b218a4325867f0502192c26c86290aea111425e84bf25221c549549068a55f04c417d52ad897a069c25c52ab9b2a34742ca8db68d971b2c2eb52a98a761c9a953c31f025a0d62952c37f07022a02951c6b921a242c44295293820200ba142c2850c191b2e22287150e4e1aa4951835311121b2c2c782df25254a8e190831725254a8603b83589113106c444529f906e226294ec27b0c194a6e0e081d8a53302bc0428ca4a52f098c0f6529587e2120a949c6d700a2466c44486eb09054a462bb8406a51f1c2481a8564a51b04243b38770a5171944306527da4fa1412944c61b24bd0dce15a837d06e54a1e2b58868a50b10dc2365283959e2fcc0eb8a60a5031ac4383527f840e0cda93ec5630fca209a80fc381203d49ee31a86f6a4f31ac492b5277839e160a93ac1d70b0549ce1598868a4e317bc1bc526f8d561bda42ac6c70cae2152936c6b310d149ae11d8272a4d308ec14852678d5a1a9a932c23b0c19) (ReplayFast.packedGroup 6 0x499e15f9266a8f70f4420d83eca8f310942865477819e118404d5475844e0cbaa39c081013551c603f80c3015d51be312867c864304e41ac431786420c5c353546d84660d6a979c04925e551ae00a801d00f50bb6009801b00f50b7e17682df0d4d0c9e6cf8326a8d3219c420859aa0bb10ac82e54678466175a177c10f05c20bbc353546587a2222420194638ca21682a30c429025e1432972c499015d088621392e4838b08840e2545f892e02baa2ec3cd0b2a0ff2a2dc42909d5516632a871ea8af1ad436988730fca141a89cc39f046e44e2a2ac6bd07420cec806870488fb0e4c23e545387aa0fcaa28c5570a55513e29e81612081513607682d50211373608f80ef1b9a044aa25c0732045512610681c103b9511e119822b0b155116177835aa073039481c5443810a02b2a20c6ab0d5207baa1fd437076a356aa1ec3b7076234aaa1dd06b04fa0cc41045439a87234ac1df8d42a8730eec1de8d28a86f0eec1d88d44811b0234857542b8c0e50aaa19c04d009e4b52a18c0b9012932266448cfb1a860b5c647542f818a31daa16d00b0e0d50ae13a941504e5503e140919699331184067809c800b3264002850b19d54f3e03280610a29326631a8693072e1bf4303941b0dee1a642fe86a10d461b5c0ab816b02ce09d41398229282a326417b4cc985a604940844c99a4720a9c1d2872b22f21c7c0c681912331324e08e80eb0225323634c86a3066e45e408b919688c71a64351818f03120cda002c5730c6a1a4c1cb86fd0a7615dc1f985390c0e506c37b8575048a3234a0f93cf04ea08a4a0a800502b60bac08584631ad6332c6ae8c491a8600dc20b80cb2832049c10f87550e92011c0208d1304fe465a231c635072e181c9e78275191a505434986f70dfa14ec29c8229000a0bac2b9857707e6118c1dd8d4688c70ec41228397191a15d42b986350d261bdca0f8607279e09d411494150dfa14ec29c800502b60bac60782a708c532163aa81b70e91303e1dd8d5488c700dc2b98575281e105c1dd8c4719923514065808104fa02646888755008e084c3a481b717e62fc42d78bf4800b0b242ba8573283e06d42bb83f30d461a4c1228177280e0bdc09d942b054e1caca178005189a105c1d88c4b04fa50b40628281186d001639585730aee0fcca038005192a118c1d88c9288c7105c06592a704fa32146458045023e084c43b846119324c0c2148c9a800b032c09d82970ae615dc1f98575024600143aa8d9f0ed2042400380eb076250c4a07841708c6303c3a254319ade4a9c65940058246032c09d82970ae615dc1f98099000a002c03f81090ed60ec4a189433286b0a0463954338ae615d4a07841708c61d2c607c5b50b82303aa18c6990bfa1c7c0ce8c70a85f1a642fe8c5b1b1e3284065942f013a0264230807f1b5231fc27184ad05021c7aa17c1230eaa1da408480eb076232f49538d7ea85b30e46218123008e084c3a5876b02120ec40758c4b254e30eaa15c5750ae6507c6b58c49054e15cc2bb83f31aba0a5c2ba940f08c650ac5b984611ac235942149302a85715cc2bb83f31aba503c2d78b7508c235946b0813921bb10a428a4463a81e15cc2ba8c1117ae2ddc60b863b086e1474230846321b95096424881ea81f15d4a0783e5170a508e2d58b7ea81f16dc2d683e516f94f3e2ba85730c6a1a4c1cb86f7191a507c37e853b0aee0fcc303941b0d46057c04f817104c60beca07942528464f3c64483bb1ad63574a14857f19f950a62b98575284d4f3e2b985751a86355467d93cf05ae509e56b8adb0b5e2b62a12cc910d261a8c17d94230776323aa11c6a10d4608bc1ad8061025a0404857540f872e32341318607218145aea078d8f082a36a267bccf722d6342aa10c2d72535507e33a85d0991b15cc31a8693072e1bf429d857707e6181ca0d85fd0d421a8c2ba827304de057c04f8171284232349ed822d05ee175c0328077215e0d64080831f051950760918c9a991b5074a0f8c8d0246142c64d4c8da8460ef46465423a84601e403a822b0a2a3532a11c6a10d4615cc2bc869303de0b2417b9423020242bc030942501da03ac652542582121d943b783bd06b232b417f8112a8470ef41d892a71a595086303941b0d421a8c2b985750af21a4c027906b041241dc85782f706460402a0fd4070aea15e46b58d2b1a86332c6488d5d043a034411593cb024603b420b82c902121dac3a58047008a344c65883230411507635185730af21a4c19c82f703de01e403a851507763592a0dc03d007209d2a0cc0cb282f020404c54158ae615e4965541383220a529f9d3f315c13226a098c9105a23222a09c2d305aa33f2957c353255e0d6267bc219042633daa08c037006a3402a07c419082e361a8a0c1c12281503694f90d0a817032c0698c50864f1d9c193540988fe0fcaa03c033006e3252a02c2eb2795500e023804318d150069af8660a7ff19743d64d0f9a1e34e41078d229a1f08741098d0ea7fb107c94853fb99d6368c2af8db4a7f319dc8e853f780e201bc1ad53f580ee01e41ad532f8c224cba9f9c5ab15c94fc656c85ad15bd4fbe061874a8ea71d4c0dd53ed867e2a329f5c5730aea08cc2eb807706b54f2e2b9857927954fa69f38bf10b6e2fea9f3c5ad0b5e2fca9f2ce030f5d4f8e2bf8ce2a7c301240228cb4a7bf)))) (q (q (ReplayFast.packedGroup 6 0x5536aa68aeb06762d0aaa6c33f2a9930666178c190b5a3092ac8c5b71851563e34d8532ab070f94ac1958aab1b4584854919ea6531844994558b886e147278dc07f01324b74a384e9b9e8a3c6c1de8e9aab131adc954952aab0f18442db932510621982ac2c7891065560e9a98584ab030f4c306557f8be61804241557d87a60fcaabdc22f06b1078e0f1802ea68b4d142c45579aa7e55541f6557787a60fb2abac6b50da555ce2d481cf0b15558eab18aed06762d12765c3891d9547a628893ab23d155c62d7953caadf08a4aa1556d8b5630b2ab5c6110b564dac4189274aad31314240530b840e4c2a93fc231055d3c76364927e9d273c741d983b51d25559e2d78c14aacb01cc8904f1d9e3a0edc74f5563868a0cfc54c5561809a012c0d8555fa8f61624210939eaabb0394157555b87b613c22cec1c50b3a162a898c04f226155662ec858aaaaf0fb49cfd39f0bb21622aaad53f00f2109c0f5858aaaa73c941d88e92901f1acc31d85af0b32203c36855518c2e095aaa7c12d06b555361a28a96aa97162c80d858ea8eb162c2c7842720364734a3a5549a6be1b3aaa3c35905f1551614a954381b20abaaa0c0bf035d54fe2c7939f03d543c632c90f0a71f0e849c751e59cee153c8f28896aa7b42d48628856a4ef16dc308931b275e0a5c44d927704dd54ee11984210bb554e63158680a65b1a3c9965537857e077c0e65535840e1b24976832f2a6716a419c86d0aa631934153862b0cfa09bc2d481cf2a5954be35e900b1c061c142f48ede839b090410181cca25f460c4428e032016186489783750d1217a4382552d8c32160aa95c5b729d93e5ea948f970a5a14bc2778455005d54a627684530a55549e22480a70c6e122aa76c6b729d9549601e806b007601a41ac82f2aa474abc17a552183be0732a8fd31b0d620ee42db92c1a5824ebaa8ec627107e1a3c37b551ba7ea546611985daa63718f430893af0b6e4c6aa8bc37d03ae4ccc9f2917aaa2b0df430895110e864ccaa89c33b073a3d12a88c1d72a1f08dc9ae550d8ca64bb410385a92251542e1c086e1110a380c1cf86bd1dbe17a4a7e55098c9a08ec153862b051a41dc13754e3910a17a4a715507847618ac3065505a0064bb4a81c42108054b2e31b939b259609ca9b0d3610cc154060a38532a9ff1ea444854fda19a1c12999c2b507064ccaa34c56d28d1427e309909e85df04c417753958d624e52a7dc543268548962a49224a33701448cd5087886e421a845c6bd21154e761c8939ca2730dfc89c54f98d62143a3c3c0ef0f0d53de08f81baa5a3179496854f58a8244caa62c2b929894e3e31e938ea9d3189ca745465825e532a095c04d02555136092944ca8bf0324a2f52e581924b92a2ec41728b9499e2b992668837106ca325421841a5082a22c131288950fe19c943ea9e7030c96d530f84264c3a8e7c6b3239d0f3e2b783ce838715c40e1474d8ae21d32539c62f14e5535606e94d4a96f0e54a5b54f1826e4372a28c44f28a14a6e106929aa64b184499253bf8c5a4efaa15c5f5285521ae321886aa6b318949ac529784524a5a8d8c6b923614986309926090bb1ae442e48538d72214a41fc649107d20d611788349bef010c6fb53b188364ec29ddc3a9277553be21293d6a60f1b1498352318d5a48c28fac41b23e941e620d9078a0df00f483753718cb202fc14a508b87464dc484554c5846e0e8c1b850158ada4054868509fa13e4e3a161c2c3298953b619f86d088eb4bf423a827094e714ec9df414b8e4241020a4c0a70ae61124438848b0c1a05240a583eb14e553ae153926aa9d30e5c39086faa9cf0e5c37d54e5837e06f403d54e39c060dc29cec6ad03d221449ce823f047a00bc161810b05f5538629c93bca9bf112429b852ea4df0e4c93754dda8f6167aa6dc84b06ed4b3e2ee85e3259d536636485a6a24b08bc89254d78ca6168aa6ac22904c60abaa69c22903d553462158677299f08c42ed54cd90ce1ef418954cb86460462a48c3ed29220fc292ac1eb24aa07b2a64c07900e61934157519d8382076a144c24305124672a63c659097940e6301860b0985024e11890388123024c048860ca98b0b0401754c3805a07b2a60c4ad297f036c27254bd8c961114314860ca28b187c21b8464825704ac8a254bb8cae0eac38c533d86fe4cf2a5cc2c10586435aa5bc53b08e552d62198464a967429433154b1883a101282ad2b101de4152149c75b0ede02bc005811285170a4c301828aa95f2ca48018c00a77b18b49de54ad913e1c22a55d1610b094c76308931ca3c31afc8f054a9847e0252a53ce131fbe125c7e954a58c8e167aa51c3fb0b562052765c1d71d9552861fd85ad1029527e0a0877b0ec952766cf9472a93718942c554998e921d7c05654978ebe510a07fc40328c6101a07ec0ff01f9525603f80c30135524e03c8514a92318bc2c5548f838207e2a46c01d002a04cca45c42900f5522620f807aa8bf0214a2f4787810200c4069811f008a1cec3a287870ede1dec6cf81130282506404d9175109640c29f3d3e725151d4e3a9809a8f0f034c2af80450e961e1c0dd54878cb6138aa42c59503fd4bee20f92fa84ef08ec137426d84da17ec13b5055a0aa044a9d2d3a50375520e21383f0a90305c413953b583d64ed40f7547f885a1442a3ec07f0159) (q (ReplayFast.packedGroup 6 0x213a4d4c7c71dbd269e1cb95df0f7656041a993ed134e2a341be96be934f0ae435b86d310ea219c2858d4a8f772c7c4d489a7073a0ae435b833f0da621d4439881b204e201c43387bb2b1613d42b785712cea0c5409e813f0e5e0df408e876502115b26263854310315b1e26696c58a82206640c9030ac0f0cfcb03881cad7300fc01e858ea347040c0e784f52346160aad2c53f0a314d161c4932883c7078cad25023899a1cb431686a92d664d148119595288e0d6403b81392d715b0e40d91aaad8306d40bb56bf8a163d2ab5dd6bb20455af687691aaad774fdc9fa96af2d7313ac7c4561b886e21ec43a90a9100e11acb0d84f4ab031b64ac056b7847656da811cf4b1e92516c2149022a7db0d149f6562dac5a1582b5ac33f2d6620748d55345899a18543f7882b10b6159c1de86630cce179c2d49344ac4b195cb1256b3901220dcb2d86d4ad6309b40b882f2ad5f4fd48e956ada84a43eab55c3d3273d5aa619c9574ad4f0e947525677857e59dab52c44909115a8e44596a1901213cab4fd009219e2902b4ec56d0c8610f4427569b8b8a4bb2b4cc56d24d95a5e312867f209b41342c55695abda596eb2e84f2a28b189426286732cb64512b49c5ad17055a462d495ec9c5f0e048194ddb9ef2034c9d284f91c5e11846ed5033873a40cab47c5c524995a36084876910015a2e0969112ad13493433a80a2ad0f55d45f65685a8f61622b41c3812d030e7494e567f8c0a1a9ab3ec3a52a1959ee1038be2acf319442cf5677872246e2b3ac5ed0d160dc2b39c44f0a5d59c626490fb053e119423583df013259be3978750acdb4b0c1e0966b839e59a614b82709bb705c46ed5667822207d419b56658c5e121ab31c57f07cd598620c8748acbf1a54298565d8b52596e1ee85888ffb073c96147318e621ff2b2cd3bb1775595e8969008acab10cc4275653931a263c56195bf17a959460e78252ac9f16a4976564d809e01442d355938c76564ab25c3b3214d59262db95eca0671adc81956478a9a4122b22d6310dc5590e44586e2ac830d1419f8a92ac7f10dc235563d8c7616bc3598598ac772bcc5108b03053a43eaab4c3dd2ad1451e8a381ba8ea702040658752a51b4a340895639911658de41b95ecac6b03b408453a581da048c9d25633806600dc27c5631ac0e222ab17c5af0d661b42ac0c5732b4e48c4318865704765602b16c53f2b6558ae4459629906e589e19f9574ac4b0eac38f51298ada44a20e6c2c50399588e1218241005d588626494b4ac3f113c878561da3461612b0dc103012e05dab0cc2b922ea1b0c8125617857e0bd2b0ac3a51e39584e17b9611820613d2914c61d22c245fc914825707ba025c24052298c3a1602882d175245253b205ac1af035a02d4882534da69a4a12ae1c37d068a0e74ae183c0ac1f13cc40687dcac1b188c1be81d707ca45ec41c8584ac1715b4321884ea4bb21d4aba50718c864312051c3910d5a48c492681e924ba46e4a23842704da028c8385585839e15ac1f2861b2b0a1612b04c3452c0f20dcaba43eb805a0faca9f51cda22a511c1ad91cd261604b412182411e3a0b1e163802eac0b21ecaf656038c2e45848bf8849264a095c33383dd012e55a2b00c23706fa094c8c0917aaa93552485a52bf8ae61b24801947b080254fc01482c5257d57fe9768be2abb318fcaec55fd8bde0ddaafdc659089e1832afcc3e5264957de1be917aabeb081c19755f3848600baa9dd2ed2a76400aaf8c633296d57be7ee84611bd557b635a86ceabd70e9414a501b8b16163c118947b2006406aaf4c0772bcf01d42ed55e58c2e160c41e88030f52216c12985e90cc1578e1ee95e1898a120a994c61703ae16dc99485830d1245daaefc3e5234a4c92aeec80d09e5576e8d184f8abb3132432f55d78c7e16dc30883e509924c94418c8310cbd575611d90eeaba70afc918924d2b5a46e4a2386c92035536ea6d958aa6770dfc99d9332ab8f571cac555d18756544aae7c37d2a2557361d59306a2df0cfc35b917524921f1a43cc0cb10f144a635f88688f7b0df48b787c70f7a3b7a407c63b0b6e18448e7880f10f607d44249128a8eb0afc35681e928e957260fa8339065d54862b686b310cd4d6e1609520a47f193c36285a0a2df0e741be95c307820a7c15a95c88f7b0e741be95c307820a7c91f86b7056a17b49ad868d247a1ef443a87b922dd572e08382daa47f0df415a839d2b8648fc1e087c7053e57263d987bf106e45ec8b7c2db020e45baae3c81d104621a437895c58bda0de2ae1c6b706fa0ad43ea87d310d2409c2f68edea2df1adca7685b122dd57069ce95b6ab7f4e74ad655bda09e4abc99655bb887a1472acdc4372b35548611e9520ab7317e4305827488eb08ecadb8637047615cc91881e908e956de2b9863124625604ad355b5853a4cf2a95c03d007209b2991c3e52a564c8c99255b38cae56c61d38ffeab1315ac15c9588ab5f1f4c1e0445d88ba198aad2c7792b4a162aad6d231249a499cad5c3d52b4956a635a8504ab4f48c492695a5884e0fb2ad1c4450911212e915884b2b1556861bf8a58a4bb1ab492e558787ca561aacfc8370da94186314906088db11b412683c0a4e71adc939559d81ba02a2acdd08f2b1556663128778ab2f188c42750fb8c7e43eaacac07100de0d62ac9c5af0cc1) (ReplayFast.packedGroup 6 0x2d6cac48af3134e2a741be8345265228cc32b83a7072e08ec40796bb16ba132c10393711691269e5fd8b5a83cf1cb44d386a90c5a543c0f38a3910ea57b42d485af25da40445514a399036201c3d884f307ba163c0e787012bee468a0f3c6c70c5a1aa4b5c86d9072a0afcae992672c2e0e9c8bc81e714720dfc14e850b1f263c9480d8231055e535404980d91bba3e2470084cb29e528e6ad9853f277628c4acf904883cf16a42d792ed0b12162c51c921303ce0dfc14e8073084a0abc7925617857e04341a782f6abcb193c2cf550f8e5a269c31686a92bca585ca8783ab0b52142cacf955f150e1b9415a85eb2ca71ad495495ecac2f1aa431686570db24994218961709e60f742c485a92b3e1b92b0bc80521da1b92af2c72d134e18b435483952b020eac285950f0b52557c50e837f0a8257b47c888750ab6206c8248af0aabf0e7415c86b72c4e35dc954550f8b12162c1ee81cf09e6202c406917f10fa589c50e837f0c2e543a4d3c72d0db2269c32b95b30a7e557c2db8bfb2b3e412428c843124ca468c1be834526524eec51852658c6a0014932559fac6e20725fdc6ab072a0afc5fd555fab3e20a440d90492abd567e2b084cb2abf4eec5a651a3a7762a6a375c6eb22fb142c7c74bfb8b6e18445fd86d506720bd48d182f697f721ec43a9161100e160c27a81cf02060bea4d3d17d17f656242db8a1d06fe0a74af281d7150e0e544d34bfb946e56d457b49a7ab1216dc5fd8a1d0bce0dfc14e95e5216a073c42d8809106e13d44d386d4a2fb195c36c8635000a0e5c11d860d086245f4ac485b717f61b94543881d068a567a8becaf72c4e21d4803c81b0dc92fee2db86110dca207c40e9161101220dc2c184f50daa073c4d3c10322f922c636c8b591162269c354862d0cae56cc1d3853f17f628d480388b316d1401e11b861706fe4bb480185a928f6163c0e7935d2c6e1e8a5fdc62d0d5215cc1cb95d304762a7c306837d056a10c428c881d0f665a648bd8b69039e406c98549a791621b6432b95b30a7e2d9c2db89a7146a0dfc14e95e51166073c0eb8b69153e54ec35583952c2d269e30885b70c6a00141cb823b0c1a10c428c881f103a458440488370b0613d436a81cf02060ce41a282f3153d22c657a95b5067e56243de8a3516ce560454f48198e5a22c44d38819200e2fec52a837f2776138c5cb850b098e3efe7c486f31fb92fee3968fbf0c5a1aa42bd89a71032401c36386d9072e574cb29837d068a5aec2638bfa9f7f1cb44d38819200e2f541f28fbf14aa0dfcb068ac3072a4eec2718b970a16131c7c4519f884a0fd27dfc6570e5a1b6431a800504761834abe93bb09c62e5c28584c71f7d401e32b86d9162e589c43d887522c242a4813917514aa18d4002839704761834218919f17aa56041a996bf15852fee9dd8b969757401ca5a48198e5a5b2440c95b30a7e40c48eb881d101213d40818bab0d5218b4b598339068a1fbcaa44baba7762eaa40cd6c917f61aa431696b516120eac2ad80bf260e1504aaf88192c77131425d4bfb97f62cb4ae3c54123ad55269dd8ab49eab10dc1f291d709e614fc405871f22c242a4301919e97f7589cb618874934f1cb45e586b5134e2c8cad9853f2062475c8dd881d17e60f7441b86a90c5a47742c449a78572589c43a881b2a4240c45fd83ab0a7e4c1a458c615134e22c426696c71eaa0a74ada88b32a9256cc29f8561105a212487d86670b524bb49dd8b94aa93195c58a86c507561c7c29f855b0ac258ec811c84910593d56b6395df099a1cb452986a90c5a3d54ad9853f0ac220ac40496b306720d145068395057e584a7aac72d2d8e577c5298a21073a0cfc81186f3072a0d4c1d58f549163269c45895df178e1cb431686a914a256d4588829d06fe18544598bc9200651ec2c781cf2c024eec55e84e31722142c1ca96cc916718ec2d786b32a9122c64d3872d0f7610dc30a872d2bbe56cc29f90312376207c40e83dd22fe212440484f5020622cc1bf829d046e22c49ae8257039e118433385a925da2fc4ab8c6a90c5a163a459ca5d0d5218b4b598339068a283c3f7c395057e0bda3ddc7bb0c5a1aa421b86150fde288c14e8237075622c459093070a7e156c81896ad160922c62b6863b2ae11fbe21b86152b6a0e7415c86b7067e589cb6888b11166571cb598875027a04fc3f7885b10ce15c4b3856d1ab6a0ae4b138a4510ea548452f96cb875658b62ad93068f77577c3dd49a78e5a18d40028397134e1334b6396cb2bbe5b44354962d0c2a1b6441690a91092195c11d860d0862119423583dd012e162413985a9052e199ab68c4cd2da220b4b1656d18c2a1b6485488490cae08ec306843108d6025c13982970cc6199c31d85a92d9f4bb45e956cbad8e1cb41cb80050c6a5b2cac09023068a0cfc54556cb899a1b6432b823b0c1a10c4b6585610a7e0eac98385d10a165b3c5898bd3073a16bc7d956cf899a47bab65c82d1056458441b95f92c4e2c4a4d3c72d072e18d436c89a72d96577c5e386a92ba62af41be93bb09c62e4428596cd89923e22b65c39716224c8c5e3958106a62af4b5fc37d2ba1269e39683970c6a269cb5f872d0d5256cc29f9031237620741ee88372d221622b5fc4370c2a577c1d493bb09c62e7c31f84c92b6614fc818850b103e3ea46d08f8906be))) (q (ReplayFast.packedGroup 6 0x14f48a28bcf14a248ec445888508d220dc7019175246f2c4415f95b3074e14fc9dd8b910d6a1404a9a83fb179145163909237228a48ec44290ed2b6614fc941d03120924eec5a5523ba0121b7c30f8a34a28b1c8491b86491c5e0e0457a8a230dc6187c11b888d11162214854917f101220dc87690310a7e0eac38f95ed0d1e48ec2d491452d2d48eeb1384f315ea0f9458f523796de299421b8623246e0afc11b93bb07522e94285854d0d6a40c46d8881f103a213c41b86432a6a2ffa91bca6522de2c9a7aac39123963d528e6c4d9088a121a8e5c2a72ba92fce282957502222fca8cfc4d9088a482a80dc42307e93d56390853d07221b647aa897f13062f3c5ac861f0dbe222c41b962716221b1cadf8bc707020f947c7919f1f053d561c8862b0c921c8436c82a708ea406c7aa838122f9406e1c8901b22f93d563638bf716de0ea47aa506d87ca5a8a80dce4d1e5b0e045934e4dac4e21d440384f307ba48c41c083d30ad62fda6eec6a924752fce19c90728ddf150c377870096bb03ac08e928c8fdf0eac2e3c55b28b1079e51a8a232646297208dc72d03ce18cc29d94b702361bac3548a7307d6171c3f78b5d068a1b1c6ee4b5d958655241d485430e02207487688092d66209c27985610ac60f7426283b5077e163c24094d51e591fbe3638acf068a0ad41d38b5d0a16352c35a92b68dd718cca5b853b0dd62fcc3f78e4d068a0df45fd86572b660e9c9dd850b1eca3ebc9fb93f5222a13a479c83b71d7a05a40c89309052139365618ad9142a15ac11b861d2a92150c21e8701103e2074876884f08d2209c2b08e27892a4af23f7c7ef0dd52fee7c796af1e992fce3758633296e2b3c5f9856b0fde29849418389056a45ec3d7880f8d6a1e223f7c633296e1b1c29d83970dfa1a5c1d3901a8dd718cca5b853b0b8f59041a9880e82371cb431994b70a76116437586a914e60fac9de837b0fde046c5fd8617053a08dc2e38345056a58040e7858b0b521b5443d887510fe45fc81387b10e8255441bb82db0792025c09d8103036a05e22e3c3eb17f622cc36396b90ae61b6471383392b660e9c83d850b1c9a236c56092ed040e171c8014e4d88b2468c7d783b51d7a05a40c88deb29e63842713c6c707d637725fdc6c717f60d146eec3a7101e2d76a238b5d00c20d6a5fdca0d23464eec505411b88b21cb4319853b296e1bac3548a73277a0dec3f783eb02360d1415a8bfb0c2e0a7411b91cb2c012fee9dd8a452a0a478452f4b5dad72511c9fa91cd06b6162c09681c503d60b1419b411b88b20dec3f7811b0672283c46f86c72d720fac2b986d911662b341d392ed040e400c83d85c78b8e0cbc16295f320d9046e507829d08b20dec3f782ff11662b3408d83a7040e400c19683f70222515a08dd4472d5e44541ad92b3023604b47138e4d116303ac94647ef86a61fbc5fd88b1151656d450648b1a34622c45448a071166156cae68a908fdf4fb43f78ddd046e0a7415a8b5d2397073c2c7858b07ba16a436a887b10ea21fc8bf9027100e1d0427b810707920ddc3a995509bbb1ef45114b5da2f61ee443f96271446185c14e96008fdf2a34ada8a0e8dd71cb431994b70a762d746ee86eb23962afc1a287ef0b5216bcb6751cba346472c1a287ef0b5216bc97693bb1751472e9dd8ab0a347132c7c4c54327051bae3968b5d1bba18cca5b853b0b6e1bac7c485b70d8e18cca5b853b074e468c1bd8397141a0a7411b96032c09468e31994b70a761bf434b901b141a22cc560953b2be9406e11d881921de41dc151832f2a9e0cda375c5b70e5a18cca5b853b0fde0d14375837b072e56cc29f901b053a08dcb01880b103e20b427985190ac20f7421895e0a0374eec50595ed23961c02375c6330a761bf41d486eb0a160eb47d74ddd96ba1cb431994b71bba406c8d1839714ba185c14e93bb173e57b431f9400a3472b2c15a837d0a161ad4af691799ac64aa280dc5a90b5e4bb45f84ddd8e5a18cca5b853b0b6e37747c4c3450fdf1fbc9fa96af2a323fc27b6cf4d2a363e626eec5b70c6652dc29d96051eda0dec1cb8ddd141d3db630885b722c2160c0e78819141e0dfc6eec29d046e580a6a7c34526892d763968633296e14ec1a989a716ba353c5898a8b0b6e0d143f74d4f8c6652dc29d95b52c4e21d43d88d4f157e294c1be95c325860e5c0538297039e09b26a7c33f0b6e1fba5aec35316ba2fee1a2880e96bb0d4c5ae8a8f0b6e1fbc1d5850b1f5e1504af683b5246d1fbe3f78f6496bb0cfc6a783d2934f4fb44d393ed06a62a3458f837d26523d341cb8a22934f56d4ac487bd1595206611d8850901f142c7b247ef9eda51fc21695e683cf1cb440c81e716d62d7c4078b750d5218b44588afb27762d44380881d10125acc27a8339068a040c3f78aa491630cfc1e996b30bd62074372480f8ad60f4c57d93bb16a21c0440e8809106e13d4081957506720d1455286ab0fdd0f4e15c86b72552589a0f3c72d0db222c40f3880f0d5218b44d38bfb153a0df415a83450cae377436a88750f620b640e7858f0b1651ec21390032aae2d741e988b324ca28ca6eec5a90b5e4bb45ae4bfb934e1b1c494892b0db20afcadf8a3311662d741d3820720063c741978a3987ee044419c9456934f2bccada8a33072e56041a996bf1539203e39688b103ce) (q (ReplayFast.packedGroup 6 0x3de437b86270c6a215437590411f361eec883837f03ce2982883c2b92dc11eee3758af50f762c8a7cdcb1114a256d45e54f798e42046a46ec6eb0a7a23741bd8f7916e22f443938c0d1c5e1b8c594888521da562c1bd86e3111637041d28fb906d61ad44344f7986f63de47cd93ed2b7e2c9c8a486b7073a49727cdc8551ef20e64396837b1f364c8c5e74f9b8dd61b8c44588852b660e9c11d82a721da14fc9859283157a2f2415a96989ef3441c793c6eb0a7a3aae2858ff291bb1bac29e88dd0e4e30346e1c3811f352376375853d11ba370c1a993ed2ce23d326e1d6710dd614f47cd872d1b8656cc1d382a71ef2447479383b703223aaa6e1c6eb0a7a370c5fdc34517f5370e569954f141d2376375853d228a23746e1811b29be0eac7dc54df875e0ec41d68f411d8a3dbc7aac22f2471370e8a295890dd614f47aa86492b121b646e19507054e4bac7a081e507720ef47b792391d8923764d388dd10a94516375853d1f36441e39688dda28a1bae37591072dc65b9cb5f86eb220e5b7cb7196e711ba0e841bd86332d9a0ae4b5a853b159e2b3437e93bd0d1e2b2c2b594deadcf0df456a56e3adc61ac446e83a12dcb0ae496848dda20e2374b5f8a8cadc7237488386eb15aa2ca415a96e18d6e0e7491b88752c4d5b7e46e910706a64fb437587272dbb142c7b556db8c8a1c12b69c8691036494aaf9c64b09b219faa6fc33f0d62219ca66887503ea57cca765107a9be1bacaf887270a165b4c88356d98a7e515ab69cdb9073e0f4cb6c8fb4a20f142c37595f10e4e537c6dc86b111ba441c2a783d320322c9aac0d2cf2a15441eaf888dd220e2f3aa6fc6eb11ba2ca4af88e2f1819237646e839f29bd426e30b909aa9bf560428586eb15aa5b543199209856a0df41a286b52aea21d43d8886722f615ac2b68db91ac6073c5fc8c010e561bb42e2858a91bb5b4c90485352db6560435886330dd6051c91194df0d2a14fc37a87070e56225c81388dca4135b6cac086b12da6142c37596bf2d9a482456756dbab021bac56a86b5068a0df415a925da4ba48de8139236adb3112429b8147251a14bab6bc54f20315b56393850b15aa1ad41a282b51b724ada90fc54f243e44eaac0d5f12b0148261d292090a7e5acc8a752098c9a1c1c7d888990aba11a422280bf09b2482425e5581ab020e7cb69c6eb0e4e567e28588dea51b067c0d28193034e39fc7318ec12b3e385288cd119251a14c2b59c44509b243c2b56c53f0aae14142808ba702220fecb5655818dd61ad428595f10e4e30341c08f951b720e445339009111620dc434957511be0dac1da958091bf0e947da48dd88925afc46f88dd0c661b5c326940124ca04ecb595321a6422212b68c39723955aceb5f96b2ad9f1b6c3269062ad9b1bac32d872b073e5afcaf886330a76478c37d8acb072e4c6c14e8a0ead7f0e7c35882b506fa4b42b5dc7c72d754b46968868d10d21bc4b5dc89926c55ad68689521112d5ace9158a0ea5a317b496856ad87360e7c78e8c00ace30e041be8ad2ac8318841c694fc884f109c9eb56238c9a541ab01c0a702f9567e0628dcca0e315b421e9070ab130e041bf8a64ab033b040aa8e7e9a974fb41a986b52aea352c43a83d310ce0ad454651798ab256c26bbd5b30aaa5412375d50f0dd51ef62aa89da8dd735dc8bc95812b121ef429d811b0dd51ef69f68ad3180a2c9cada87bcab1335dc4d3c11b10a91bae8f189a70dd556068bc83810dc6222c442883721da55d41a293ed157a4eecac05179abe235dc08d850b22f236e41e98855164d45e608d83812d063e541c888551646288ca5d88b30d8a2c82883c3812b3e56226bbd179220e18a46bb96030a761bd434794baac07142c56983452bc20d4c593839d07563d4a6bbd179220e142c6bb55f38b52459a6bbc629296e21541d5951b164e29941ce8d772c31441ea879106abcf0ea49c1c6c70e31441e8bc86492bce21541c086e3110a43b444588371c5e18a49c191072bd9579eb418b112bc31b1c1d49168a20f1364883558992fe260c804918314a24e745e35237acea219a8bcd5890e4248dc569862922f22994053837d068a0a9c11d82712ba7073c8bd87b910fe55d28bcd2370e42562456982b506fa0d1412283990a161ad48bc9574ab87171433f5589aa1e5622adfc6e327da58c2acfd62b162156261c0923721e61b8c4458885106e43b4aba8345157a5606b238aaeaaaf0ce419881112b51553e804888b106e09141cc954f27da55d2aa7d009111620dc234838d0d8e56cc1d3853f0a161ad4aba8d630a0a0ce4434811105620cc291bd50f246d2fce41b846917e5546e1c891caaa1f1564a2bc14729bd5006224853724464464946c4ed09de588c30652378e423d5491b928d179d4d1631484d92b4548de7aa934514a24024445962b08d220dc91b4349906e202427a86d30692042298cc339263214129a2d345070238bc3718a23110a56cc876853f20924eec5225345a012222c442883721da4d1487996272707591c58250f38c92156c26c90f2a68b402444595b30d8e0e9c29f883708d21ad45f9528d8e4229949468b27264756cc29f93bb174a412435a91c107ee0fec99153298b5a2ffa991d00317fd4a3639086b7067e0e7415c9175220a1f1c2d487bf24960c4c5ff81f50d8a459a8a2cf550e42) (ReplayFast.packedGroup 6 0x189c5304435816a1bac32b8435135a2984a7081e6935b195c37589ad016a142c7ca8f771ac61c54b0c8539277a54a458f83f315a70f947c044358dd626b421a82c914bf142c6a549ad946a2bd4ada9105267a2dac2d482970c4e1c8433e49ab88da02d4346887f94ce21fc56a89818d5614e4192487f8dd62dc405a960d29c22fe221ac6490e4210d23dcc6ab267111b6ac487b910fe11b428580b5073a2c9c8d086b51116358c434836b028e39c2236c87f0f7211b46068b2912fb58ac8d0446dab1211b41a993ed1a8225f45328ad3164e4ccc93987c692fb4684b158885151a288c443ce03266511b6496850b0f761c54388846d14ca2c9c6b1961888db4684b18846d11160ce434a86a51012584a236c0b50db6187c8d0962b111a222c4428891144645848548e030e8208dc915837102760ac429984310c0a1a9c3568b1f07ca221c236925e925b142c7bb48dd8c921cb2443c33907ca200c404925f039e0bcc08184fa90ff5624426c68d10971c9c3ddc50b1f291ee63758b7116de28d480488851c0645d457a868d816a172e2ac95b28b93190480a4425a36e1c1a1e5c64708490c9637c884d0df902de85c9030816b02d4358839f2d7e0c942e480b706f60f2c55e96e5086e2a3496882b107be0e5c50743df846e188c9698641074a2b3478e86c9040e4bb408a946d065d0f2e05b8395064902de05a83250b925afc1cf83cb016e41041ef86f70d56283c5658349047649dc56743df8c4e18d45308a5d05134ebc44395f8816f0f2c05a83250b9202dc21b96bf05120f7c54691e5087317941e943df8dfe1cac05b85c90dae172c2f286390c8219141ef84390d1a0e7c3588349054e2c7c5cf80bf067e0ae4a6681f520b51a361a48bf0887310e452e43df8dd65adc1e98a22851302d437f872b07960c94b5f8289141e0f7c3208acd2d3621fa1efc0b5064a02dc2e585c885131bac37f872b016e17242e586410c8a0a2410392ed2d3619d421c83de85130a2452f45cb886e47921e5c0b5064a02dc2e484372d7e0e7c375823706fe188c8b7934725a618e41e58f7d086a0e945914435a082189c92e86f71f0a1aac1f28aca879702d419285c9016e10dc1cf8623046e0dfc969864122de5afc37f872b0c4e0f2c5468b210d5610d458f84398a9e475a21ac5c50b120f742a791ba879702d419285c9016e10dc1cf8623046e0dfc96986450c821ac496882bb109604f409f83ca884b1714a6e858887971bfc39586eb0796081c976969b0cea4d241ef83e5074a3dca1efcb9f074a02fc14543cb935626b45d083a5017e37fc059875f0e6a0f2c1ef8f7307da10947bb40b7ad7e0e7c55e86ab016e410437b8bc70c4e18d45e5868d14a102deb5f8abd0b921bfc39580b7162210d452886d70c9a0a9c1a48475178d10d615c839f0d620dfc96840b7ad7e2af435586ff0e56189c4c185c9057e585c05b8a512d122f1c1a4c61b07ca189c36b864d054e499411d843125d609cc0e7809726a2497a05bc3a50dfe1cac4bf83490c8219145e48b91040e4bb480186750b96416405b828a86931ac41bf839f25a20aec15e8623046e5afc4c0897d0e0a4b4c44c8439086a1cdc3b583488b935afc3758a9f072a1bacb5f8a9f0d560e7c2e490410dee2d9c313863516d628d4346c29d2635172637596bf153e0e7c35886ff0e56172457a82b92d6a4b445b4837f146a0f4c2b5968f16cd17263758b592d7e2a7c37f872b0b920dfc51a8289857e1aac31386fd05120a9c11d948105ed172637586ff0e560e7c35892d1057a0aec1d285c923ca0e94320864516d22d2c10392ed017e19d414545c9926224b421e844108862d2c39a80bf0ebe02cc6ff4325816a1bfc3938f26816b1bac46e86d70f762dc45e8832506f60e5456a82b5072e299c11b960d29b61a345fc813b0d5218b48f1816d016a45bc59440b585fe2dc4533862317a226e44de83a50f723004a5792ed257e10842e4855d01691ee621b856d0d665a649ab881d0c8640c45d3853f2a811a368b7868d16510c963758b71064a41045fc83e50f721bdc3558ad5068a0df47cd487f874a54223dcd04117f2189c31a8c0714ce16dc1bf8f9f26923e12192c32516520ae48b78a67220e5b9c35b872b0dd62dc436b82a70c9a499423a92eb2b0a2fe2192c32515aa1a34533837d068a1cac36b82a70c9a4994ae992ea8d1b0ad41be83450e56189c3758b712c1a2fe4354969b180215b435995210d1a21d43dc86d12ae645ea192c72b0c4e2f443758b710d560afc37e887f14ce376c144c0050c4e1b5c1d282a70c9a499411d9269051a0a2405f832508ae0f6c3534ddba3720bdc17a8bf90206073c1f2861b2bb6497a43fd617059208dc1bf93231e8a0d34aba86eb16e221d440d90310a7e562c09d837f05fe26e44de83a510fe0daca908c01295e4bb42109059037e02d243fc8751036562c09d887f0e82201c31183c3036a376cb0d4f45a6461bac5b88623057e0bdc17a810302ce073c9418e990f46094c1db83a51e894c8e3758b710c460afc19c82f705ea040c0b381cf25061e8c12983b3077e5a9a941c80909e91eee46e8f7925061eec1ca88dca50721548a4d3ed228b0d4cb6e47bb91ba1eec3559145229149769a483f5084619ea8a4d3ed06a63de4b6e51459ef221527cdcf4f1f0a4fd41fa47bb91ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec31895faad5b192c25e56a78996198ab50c4cd0c2a198ab4fc6452679418e36d85750ca6418ab47c4cb170d570e32395c2a6ef19fc24185a926ed393643a88730e7a402c7265685898a158292cc64b24b14cc69269331265549c6938851eacab187cb2a56798d561be2b2ec2370c2e213a9c6c2b90a8a4e32b0dc4cb099a2d32b09c4cd1535549e36b9526a62b19142a59314a9b7191ca6d526f8c6a49baadfc6592b7d583e32c9268ac1b08ec32682a70519580e378889f0f9620842a7870b2bf3179c28f55db8c160a3aae9c54520614b9e0e092e703b956fe05f828ea043152c81055ad8a96132c2b0558185720e8cac0559784760a3aac7c5f90c0219f2ac4c6470b4556162b583e52c1d55ce1fb963b0cc555661fb8506aaab04a408c4d4b8e7a352caa7c3650dc5550631985350df554c631281e38d5a078aa97d2cf29f9549e32c9264a653425490e47bd8aaa113cac787bca173191c85c5321a652177c2f293210dbd54860fa83129bb7376c0a455098a6e580aa83c64717214bfe2f992fea9c3184c36f52ffa5fe122c21184e8a43718cc90d459d8d1e1672a6dc6250b8a536a8bdd17b275d537e347883ea9bb08dc84554dbad0a168a901c4330cbe480c24e54af8c4e1aa41e552539116221443490ed24a552060a38434a173189485c509f8c7a427aa36c13b24454fb6827828ca71b1fdc95c88990bca21a2896c237070e40248968370a6af16dc9b49324a6a308dc99ec4332b2d4ca64338869112e222c72653238d62440289dd13b09ce39da95fc61d0be14ae638188992da6225a946c5750ba2372a8b8d171231d49ce3649678a4c34ec4241523b856a08dc0eb837727ca0b72904c6470d922e4227bc809106e13dcb2e95ec88e70e5423951db8a7e1c1a8dbc869103a14627fec4f51ffa14628bdc56b0d62476a8b7c0bf0cb243c48a4c60b052144160558294a1c7380c41950c38d560e5437b50b98b8a19f2841c64d0db618a4a0050338b521662812c5572a81225644a8898a02b180c1394f9b8a6e4e322c4c6250b113dce15a92d09e8b18ac1384f2d84060cba793d2831115393695c86de9bff402c70193629bb7180c877459b8c82166a6a5c81b0e7a438c28e4d41972220725fccb9111152fde327930717e314fc5c84bc98b6e2fc25c8c6b508d220dc28092032bd92c868129332962314dca934ad3a106146a566c6c708d926b6308884e91bf07acaaa9558909b498436f484b8d2615cc83782f48d1b2dbc5d284c918090ab64d68a9e83cf142c1568d4b0d1a142c0f3884b0c6a2134b5f9208909b079c0028635055a02d456a86b10db608ecafd8aaf0aa642b444c84690a020fdc1fd90031599212e346850b055a5b54393839f11bd1a3628582ad0d1a352a375c0c728850b1e16282c6855b02d41568a6103cd0ab637582ad1e5a39340f346eb83ce0e44425850b03ce0e447ca82ad109a1cb432486ea959f55f4a2985328dd7079c31582ad0722142c05a86db0dd608ec15395b7159e2b4c5fb9033163d21363758af520662dba156c1e7016a298415643e9ad422262156c68d0e4e079c05a86db0dd62134590850b055a2c441c083e5181a0e7ca8f8fc7180a4d24315925d1ff2191c99442ad87220afcad691b92462493431895a70d5a5ae4364834d069e0fa42ec802100f60ab4051484d83ce0e444264b69847654c2590c38116dd1ee600287b896230e045fb4acfa6920fd4211867e94c314e423e4a5f8d52162a4d6cacf09922aba4bec55923511d3e89c879e886b113c4d643df8c4e1c8437a41e783ce25f41ca8a5f016a051c21a839f086a1d3c0f3897d072a02d429c837b0d6202d437596bf046e4b4454f82b10c460f7c43f8431155e26b62ab852e8e9f079c4be83952d7e283a21ac1e712fa0e5405a8539086a0dec36d86eb14ce26f45b889b915aa08dc31182b52c1a2fe431691e30e561934b4d8c010ada1acc43487c706ee04ec88c8431089e1d3c3218ba692fb10d4393897d229202d40a3897d03ce10d41bd8a61164e30341cf952f10e6589a4bec1e7073202d40a381e70592142c21a872706f602d437589ad14c22dbc5328c0d0c460e7c11b887f1cfe2e94227852f02da05cc0ba8ec112fa38fa530c1e70592142c21a87270dd648ec44588091fe605b40ba8a60935b079c21a837b016a1bac2ab8b1116de29946068ba50c460e7c4d64b11816a155c29f86eb16221ac4590861f073e495a590ca3516960e7c322964096230afc0f3850b05fe10d4393837b016a1bacb4f888b0d6a11a494696ad1f69298673f84f51d8225f64be8dee935b08dc43f497d81964e92496ce931ea510d63468a5f0d1a079c1ca84350dd628d4532897d144510d634681e7072a10d432b80b50756051c38f93070d361c6c9668431046e142c375892d0c46557c5938b21160a46842b686432185078eb5c81e2925b2dbc7178af491bb409cb3a83548e3714ac0b0853288db1c6c46e871e886b156405a41e7816a079c37f84352d7e26b4496850b08da0c943558d4a935b0dfc4c08a0e925b0e9449649ab807a00ec17d492d83ce0e7c496487f8c8a10cc969446d886a14e405a443583ce562437f884a83cf02d423689ab10fe079c21a839b016a0e74511855923524c1c3908b2111662c8a0f3c0b50dd60dfc1be8a0f0a721aac9de86fd03ce) (ReplayFast.packedGroup 6 0x20dc36785a925da5d04596484da34221348318b74ab9b108411685daa3d3573429f87190ace47a4327868f1722222c81655cd8ace57348f4559f8d1e567c36f85e12385567e3478bf8a3d31ab4b9d83a523d1555e34b868f2be947a62b386530ace1ab4b9d91e90d2e3c728f4c6ad2e76159c38c86ab0d2e1a3c08a8727070247a47ca82e92be92ea61dc86608fbf1dac3ef83e68acf079caab87190d5a2ea435996072e865d1460d86ad0d561c9c326871907021b8c445888f106e1cfc36786d30b52567c2b185670a7e131433d85f90c522dec26390f11761567e1da959eae93142c7da57458e321accba25747873e0e043829095a12a1b8aba1c7192c0e1acc35697432e8b19042a48703242a226444b88370e7a1b4c1dd86e2ae87306c599962710ea1cf48d0900916f6546c5385741ac4e0e847264ba98d5a3054358871920322f4c34a8549241a1584262961f028e2ea4911902116e5555e35695572e8214fc356973d110a43b42ac855b17a641245d45741ab6602d45955557ae821acc34b868f2b660e9c29f973d111611a441b95570da55d0635986ad0d561a3cb9e888b110a20dc87686d3067e0eac236853f0ab2156c5899049160d5cf68168718ac0f1acc30985af26fd35066a087008e331ab435597411842307434796070cae5cf438c56078d5a1aacba08c210e5a192460e973d0d5a1aac60e81e72e823084347871f0ab2156cba18bd9175e2cc4b038700ae871ab4355974118421a3c38f9743183a079c2ac855b17b22ebc35a870117e62072ba1c53f0d5a1aacba08c21183a1a3c236973d87525cf2ba0c6ad0d563074b9e83a50d5a1aac60e86b103ce1a5c2a48bf31132446c60995351e3a21cc08887e50a092fce3478bf2ae7f19142a88702ae5b10f4b96573d816a2cc2b9dc0b516655ce62d785ab18395cde263843323dd5cd699184cd17655cce8189353251148563589214ae63107c203452b889e155429555d39042574ab97c4971cb95cb632291e4ae57113caeb563b8ac20fdcb1d57298a824442b93d0ad113a5c9639f9720ae470a7487d5721898e151c2b056ed898e151c24784591fde3f94a2596ecae3f1524880c6bb22015c7634d971b828e4b32566c3a915995c663588702a033151480c57178566219ab8ac545016d5c4e0e79098ae2302fc25e570f8cfe1a0c3138726ae1b57b494f8e76a28308348a0570b876e3d5a06ec0dd055d5c2631497078e4e19f2b82c701157540f60a3903cae07111426c8482ae0347648d556ff89b2192c88156fdaa5a456490e51098a8e158488486ceadf7073c2d49098a173063c147504d8c4a42e42e2904ca03b0e0480e5657acae45d2995c23b054e0e4499556f9a13207142d0501da04e1cf480e8edea5cf0834973528d8ae64a32425c6a31095598e20b966287d718bc1f555fb8db657ea830c6db20c14e162a29384ab871894ae156db8d765b6a2cdc6b90b35473631491cca4cb1b5c932561f8aae587a93ac61d24e95476390951ca8cb03eca3256f78b5216b42cf8c2cadeb01c427556f38b5216b42cf8c26ade301c42ed51778c3a49d40eb9176addf186ca9544758c9a0a9c23a56ed88521392a73c63529cd579636295e4add7136425c56e9903a1c02b73c4c509115b961a98f6aadc716bc2d68ad8adc3131426c85610a8e2f12a5bc867296d141e02480450a0d5b7e40488372d2958a6b14921cadab18b4b5c552b87ca52d26edd52b0db614dc6ed565b8e860dc29b4c5ad26d246f2b14c5ad26f9575e05f9004975710cc5d554b5898e52d2ae2c5b726f24d7cad3537b8c7616bc9bd55a78c7e132c32f555f8c76197aaa0d5f114e607aaa84c62d0d52202441b9144a6f74dec36754b78f1221d44029145acb61b3a883c72b23c502d628580b50756557a37cc147035502d635b82b92c4e21cc05a87272dbd02d637c80b50c4e0ae435b962710e6441c1be837b087214e49de847315ba15ac3c446f9816a189c15c86b703ce589c43a8807220e0dfc1be96d508722b2452d94b716ca13ccac283dd24622f6a05ad145016a1be40f3872d2c4e5b54883887d0e7e25f41c0872d17362f9c26591a9142b14fc2b046f9816a451421c86f903ce589c883887b10fa0e041bf88490e7e30cc5e28a850996158429f8a150a6e159c5c783bd21f7185487d4e2f828e542250ac37b06fa2bbc5028a012a523e5c11e81df10a22e3cad395d718411be605a843903ce5b547178bee816b451421c80b503ce589c883887d06f60df41bf873f2b8a5b84b1495410a72410437d86f90c6a1aac5058a151412575c5085629ac5246a429f856109962ab49378a42ac5358a452a56e1887202d488396e10a72589c43a86b70572142c6d88866adc30dec1be837f0236571639595c50a720c9437d86350d56286a05ac5172daa02d28a2c6b705724514396962710ea142c6dc8866ad6b15ccb5a51458d6e0ae4b138873228a5b7e2858db90f11571652d926f1591451617f82b90d6e0cfc1ce962710ea441c1bd91450a72046c3955145ab8a1be43559144ab8b409c395811b089e1554297813b2b8a219ab6ad62710ea206c35b82b910ce17ac37256d386a63dbab66c23b054e0a3ab14d26f158510e6b1483a30d6e10e438256b786fa0b62938d027103649c2b14d6291131504e0c99412a78b18ac32693c4ad6b)) (q (ReplayFast.packedGroup 6 0x460c445846910120b2435d85490f861414ac084f5023e22c2a36c39f226d370e08881ac8aa30e0424a43e99e0e154417484950c321aaca368a832a02223444290a921da0fa45e1952b0e022e345f68727072214dc6e143e9aa0222348b083e90aa251b4541849505d2186435586930d22546ca5e872709b2192c315867b223e16a412e8f850b01546e2a8849505d241b45c65501892a4874174546d892a0ba430c86df07d21544a368b8d1e0e0ba424a86190d561a4c348888d110a45fc87696a307ba54045f68701178652f48e68235012e546c12b82970e4e447aa8dc38d09295406a8096a307ba221487683e90aa251b45c68f072a36051c5f6551b827618a4380851d178610c426c91cd02be120aa80c55128da2e3434a9222a8db12549a6d06d05d14d0e39e921ca26f1c2438385e9226d44be30584b10529434e14b82909e0f3c1c24a855118164e1c5e64f07892a0e042a882e90c320fa434a869318160e7ca8590d3225e2c945fe813b25da16a47838b6d08925b3c2998a630a7e44b434492568a13599c2844551a6861a3c2a8916317994d0e24a82e90702460c4458469101215441f4864905924d0c8bc82ff070256c429f87c3036e13d445885050a061afc1fb900317bd4d0e24a83810aa21a3c8b196811631458e2ac96248aa3154424a82e90c320e0434793430a7e5892836d06d2439154624a83e90cb60ba4164868f20a22e8cb12853f0aa1414634787ee8aa34874850915f29ea222c44288290ac206e40db880921da13cc27a851b07c604f4b4684d2892b12543558551186a0fa417482c90d1e0eacb1285c70a7e15646048bc117d6475c38086ef1716207441181b72a36202423486f1150213d411b917506fe0dc445886890a0912561f486ab0aa230d432482e90d1e0e6c38f8c090a7e15ac164855b0ab22f045f5843d0e02207c40e90ed2d921bbc4048469104e2e2c0db84f50ac2546c540839d0c3a08dc458884f092a140a7c2c3dd2399352e0a3922297570f9427c45518d563e145e08c090a9640fc1f48bab0d261aac1748d4b1f0a15445f596cf0d2a225c8138a81073e51b49154551978219142b5843d073e154444d884f0c3a546c54045518aa243aa7c2c3e917561aac174856b09b23e145f58445017e43c460494c70a7e0fdc35d8501102211a440d88671132146c372836b0bce1c2a7c2cbab07d21364b0f4bab9f0a0ba43558b8b0c360f946a5856b0d2a2eac2a78bea9f0b1aac5c582e90c360f946a5856b0d2a475c5f58bab97163024b8d8bc10c8a131c5d54d4b8d56352c11b8a809a970e441f486ab054e18ac6a58beb0bc608d4174826f04e6073c04b8f8521de2e2a7c2c3e5269a4a226a5c6ab046e2a041c886ab07d208d411b8a810d2618acafd839f0d22588c17496cf17162f0415385e325d6073c92f883320165b6a1f4c3e922c63e146a58be50c7a0ba4828921d110a4b9e8058f9b8d761c127c2c39f1a950fa61f48d4b0a923e141f4853f0d2a2e8c22795009f0b352c1f4854b20a214fc601869505d23e147cd8b6ca3cb0e7c897505187d21aac60485491a950fa66a582e90d5654ec8288c0923ca2e2c1f283e92e3d479635590511812557ca9d8d4b0d2a47945e092e7113a1cfcad68f9aa3cb1aacaaf8d4b0dfe1c8c8f255ad8aae56b45e0505185d248746a5953b0c7a22148059050aabf352ca9d863d05d218448b186ab17d61b7c442900b22c6352c88d870317be1af476e8b189f0b18441f28f85234154ee17486ab185e18646a586df110a402ca9d90ad177554ee6a586ff0d561c8c8b18be523cb142c2ab8ff6a2c754ec6a582e90d5630bc604863d0a8a458c5c5955f178210f48f251638c220f9421b9031099a458aaafcd4b0d5630242a28c2f2b9230a488d889b1092557a9c6c6bd271957266a586ab185e18f437f87230d261a44347931115020a74ae49621a16a57d689c8856ab9319442d492ed0b42142c5a18f3d074209f47da555f85d21aac349869126d64c44540553b9a964e1e35d96d6a5cf352c35590eb22360e846148edd1685456e31e8708a157132c8f886de9f0b42acb104ad395a61b7a783d15b1f81352e17486ab13b630c461a86110702460c44688491e0e2a0c6a58f85185647a62d5955e9f0b276c61886ab0e4a30d41c08f071506352c11d82e923062214701888d10921844356868f0ca63b745a28edf0bd2198c32f82970b52167c9d8839121de3e141f28b8c9dbb1ab476e4f078d56276c61a82e918620e048c1888d10921ab4b2b936b168a30ac76ec3a52a76555a6a5cd4b1786132c6054d4b8d261a449888b8d099a302a4edc6ab0d1e1cb4a5d47198ab6276a2b3c54321750ba62b386ad05d2307c8f48b2f2e7a221487695b30a7e4eec2ac8bad20922f5a174c6ad0ace0e7c38c838123d22cbc3498691074a0ba435c864121a2434cb20952f112e184c30f8a6d1a96305c5bb962308922f5a174c5670d5a0b2434a86930d221a3c6089557040e0ba416f8f0725ce3b728f4d6830e3116664458837111a211435986970d1e1664ae486d0a0c71934830484d87560a322b3c71923d2079c2b386130dbe2214805971e8acf1c648f481e70ace1b7c2ee86e30a921ac490a8703113220dc9c34567a3d21c640f3888b0ace1ab442686470d1e15245c8484d8d6240645ea884d1116) (q (ReplayFast.packedGroup 6 0x4fd4b55444b8cae15cc36c823b0c1a07d4101844b27762e8c32186bf179a2e8c8ca9091108242845398c0888971afc4da89b30896435cadb8ba315a2190c1fd82b528d153b61ce94e3a7762c92a5ac22d03d95286af88ad0a4730a1417d82f7045648e2866d0cd24954b3e1428324a4971aec3835205a01643b42a795f91ced461e3219090a0eb1abc35c94af17f93e06362924b17f93506045802e8fe308dc3f84bf38cb61caa5f8d2cf2a5e538c37044b5896a0a2a4edc67524a9045636486512c9a081c1d280bf2c3e58541458115012522c6142803d00760be2356d15120e91aae142806b007a00ec034954683c7115422481e28b8f157c7d444c18de63e0224ac5010a0a0ff418084c102250fa635a8547243a222c5f8880908d220dc27a85050da6049445842e98c865282142c4950d1e1fbc2e38285296a0fa417482c903ce4874445880909ea20dcaba812508d21ad45f886ab11621412355c5410a8e2c0a2e3c4950d561a3c1d4846d092a0ea414282e90a7e3504445921c850b0fa40f394b507d2125435686ab0d1e142c4ed864917e64eec2e387190ab60a1405a8b1a850b15047f7853d0c52111426c9187050a12e40c78f6727623afc1dd859f1f212fcea5a83e905d21aac9028bf317c23c745cd4bf387d202d4a7692050d5652d4a7583e90d6a12541748f1d0e022ce440e83a917e553b690286ab296a53ac1f486b5092a0ba41648bb7161a16b41d495ed1a8221d4439882b100e1f942b184f50a0a06dc45852058d5652d4a75849513b6192432d83e90d6a0ba434795070f46207441594ed0e02475c28c85610ac62d544b8896d0bde178421884c501a606dc314920507ba0f8c243913f012e029c526837f0532095aa76c3e90d5652d4a7586b529da21cc3f2850107ee52d435583e9016a400c58d54ed87d21aaca5a95ed2c4e16a49768b1aa9d715042a38b9aa96b12543479162a69b1114b755343816a2cfa004c00903b1440e324910293b7276c24a50978c6e425a78ec6b507f6190c78e510988421012822c62b29d53e1635996289dbb0f742cf4a158c324a5490e459f942a120a24ac3e9092a167c17486190dbe222c41b888d22c254b40e786d50672202427a810305e60dec76e4a1582ea121a24aca15092a1aac1f481e722122fbc2cf82e9234e2e3c314934d10f621d48bf881b100e3e1438084f3178a192c82283dd2e05411624a86ab014e2a1411b82e90c3a025c314847b26860dfc822534d87d2167caf64f859036201c38084f31f0a2f12884c6950d560ba424a859f07d2079c8848a152bda21d443e88070e7e13cc1ee96e1089218a48d753438d56459e3938680a2132e3cb8d861b1f820f945e2883b0fe652d27fcd5ad1f813b7617486190b3e0fa4b1c86e0942b12541f486ab142a481c17483e90b3e57b49a18874942b1aac2cf86ad0e46142c7fc8edd0ba1167e88482e907d216b424a8a150b3e4d345c1459fa21228549a6859e9e0f182c2414a15a9da0ba488483e90b5a16dc24a868f142a4a2c5f48c07243a222c23486532de60fdc95e4a1585d20fa48848a1517e358ac90e4a15a9da0ba4884861907d216b42d484950d5628545f18c010dbe221487687011e0e2ee250ac68f0c8e16a48b3862929da0ba488483e90b5a125435587270cf61314aab83e905d2079c90e888f0e7e28545f85557acf62c72a8dc6b50a0153b634a8d4aa2131aac3939108a40f02d45a3510987d2125435581e705d216dc61985ad185a191c2d4910917de481c5e285430e02475c876859f104e18a4b42867aa40f5bfcae38b8ea2131254355869522125c6c5e2510987d2125435581e70d1e0ba4a7685b7186616b461683f70d1e191c1f482e90d6a151c280920708d21f942cf882b10e618a488452078d6a481aa76c5ad0b6e30cc61686472ded2fc61f481e70d561c9cb94459f892a2fc41f480b516020e9417483e9092a2fc43558b8f243a02d4580868f0d6a222c23488372c9257b4aba8b890b520ce4323859f2ab241ca6a0c3e90d6a546a5f8cd4117e2193c1f494ed0a7e567aa76c68f2c492fc61748d4107d21a3c90e888b106e589c5f8916315e52fc634782e907d2350490e888b0c9e2fc4ad84d4187d21aac05a8aff07520fa4355868f03ce02d457f864f260e14fca768b63277635045aa54ed8ab24c1a992c3e50d6218f42db93252b0e20cc8b0900b10f61c141d986d090a716b44295089a11243c29b3c381073e53f224ac3e9092a15240f34f1d8b5a4d9a51cd557200628e478e540d87425034a7656418c3216dc90e96378c7a1ac4446888b110a212441b900b0cc21b441d993aeab5b45648d0555982225562994c64b09712ea64248ba8a4c318a422280bf09b24984a63468584b20334129449587d2125417486190d624ca438381e70dbe222c41b8684a6530ba4994849587d24e541f486b105d21aac34796412c6e485459f95ad11321252b1bc3e92c6e0ba2b20c3e9073e4a0444c86b1074a546ab1bc5ad223658dc44c55c988722c32ad6d507167140de876903689cf1c04273973eaabf1a54b8d553b840e583294fc6b1253d54ae994911aaa372fcc1f4529f87024a7aa80c64724014a7e8c188852016125290ac6b126464a7c9bc4f078e4e5bfa342c6b10d0a48522a8c6b1092b0e7c38343e9892a3c1c1f482e90aa2) (ReplayFast.packedGroup 6 0x23c5e68539277e2fd41f2922d0d2a0e5c22c83d10d162e8c2338c0b29d2300c27184c91eea3dfc38a952907e51a2e0478bcd0a56302c233c6bb25a10da622c808f179a14e41e8823726660e0c3e4916122fe21242338bf50d5218b41b48c0b0e42300cb91935d1746073c29590992b56163a1b4c08f179a21fc1b4446783ae497a0f1c4ed09de17e40f143d1811e2f341e88ad108ce302429c85f1872a59e2233c0a3011e25f45e643d1811e2f341e8897d18150f460478bcd028e1bfc1cf80a3181214e4a73843514c62e8c99990292db5023e1e88c0b08ce302404788210d76153c1cf903116da1ee4af88f7315a10f463458ba308ce30241e8863316da10dc3168bf50ad6189c601863514c64eec2f88b252cba1f248ba43d187a21c123c5c56b13590f4632a846718121e2c3908c0307a2298c00286d72776156c2f88b2505724c443f780bf04760eac9b88b6d0d5e1b147c0829103ea18545fe885b052e55cca3447b986fa52823c5c4af0e0b2e8c345c08f1042591a257c55b23510f461e885eb087a2e8cb0c94e287a309142338c090dae1c1434587210f16300c3e49175164a1b1c9dd84af0ad615b45fa8bfd0d525414801802d07b20f44933953e895f185c11b84af2a7a2fd42d485ab25da2ff2345c2370d16300c30b87b9109e1f248ba885516491ee604788210ada2ff4ad292108d170dfc11b846718121a2caf0856b0ada177c5928bf517fa45d4354874320991e2e424917f06fe08dc3908c030c2e59749ae90b50ad6073c2d4909917e91a2e233868b18111c162f28467181217c4601868b8e425784b0c8b24895f08dc1bf84ae8be318fc31d8ba32d962ff2257d0c52a7a1e7c2d4971326b9119e051838108cd11be821837688cf023c4109647174653b49dd929d16490dbe23785e108cd0da6a408ba286c715d42b985d686bb187cb1f4115850a0e5419240a3936a26cc08a861f0c3218845b68bf514c6028c9ce8ad0814704542f185dd18160e048458b25073e18645fa80a318060ad496886b92d362ff208ac38118160e7c1ae836314c6045459282b922590456605835d0c8a2e8c3208bfd13664bb435d90cd25a2153c158811486c7302c3208bfd0c8a2e8c0518c03054e08ecadf82072a162c921aec0a31806302c840835d110a4b9c605435d846e298c9779556829708dc1c3839f2101028e3098c0b0c7a1aec9b3408f811e5564604408f811e052c395808f18160d7405182350bda17bc11b8a630c6a0e5c8a6904116da2fd4ac686bb0f15028e0478c0b06ba1f2c1cf837106fa0dfc568926f14c5023e3e580a315a20df41d5808f164a0d4c8ba9513072e298a047c0a315a20eac0478b6d0c66195c1be814b180621843d386c72b664eec5d1863f06c6298c11b861726ba544485a81cf1bba2fd21b1c53b04760e5c40c8a73245a41dc34b93c6811f028c32b814b180621841b18b252b660e9c29f93bb22f22e8cb9190fb14c60a5c31a823b072e4c2c146826f011e41da1b1c7cb01462b448ba8a6305fe0d4c1be83972ba1028e32b87cb01462c948ba8a6324ca08ec1c98635050a26d44d983ab06c62e8c3f7937129721b1483595bc86c71f2c8ba8a6324ca10c411d847d06c614e45e64363a2ea298c1c986350dae26d44d99647103e57c4ae08b6d2b1a2fd2051c35d0296300c43087cb0146298c11b837f06e253b45d1972320e9028e363814b1806211c31a87b901460e6ca768ba30cae49941ed950517fa51d443585ab17e9028e0a58c030146184430a8e6e81470e4c1ae814b180621843e580a306e208d42f483a7266254345fa8bfd0ba216ac7bd40a38f7218d415f814b180621844da8a612be22f345b6843707524eec5d184e30c7e43ec2648297077a35cc0518eaf0be22fd4a2995b3030e0d9c1f28e7286bb052c60187cb0d160ad415c8ad1164a1f5c1b4835d06c60d943828c0b06de30249158a6314c257c45e68b6d2b3618e431f863b2b6649945d18bfd095e400a1b7c38106d30dbc1b4814b0fae0ae4592868b180642dc60586c729da2e8c8b1863f2a5e2f3285bc39f06dd1f5e60186170c26184430a8a631cde30221b7c14b1806223c3828c0b265630241b787d70c2e184430a8a631cdf2fd45398b6c86df0ae459282b515a226d44d9823706de298c32b83a70f720e4c9329537216e39ba3ebc7051816223c0a58c032656302415c8b250d16195c3eb8a6324ca10c42f8863f27762e8a3ebc88f0296300c9958c09056a2b4414282b10fae1e9c14e935d0782073c19c839505e94cae30986e0a0eb57c45b647058d12052c601889d2139052eaac8c090e0a18ac44e814b06fa2b448618a610e422f34605854f2329052eaac8c090e0a0e5c315889d0f9620ec11d82a72da209bc5b681cf25122fd40a5932b18162b441cf9075056a4d8aaacc88f2059555e568932b23062fd295fc56b046e4afa382ca630e0a298c3e59175164a223c42a8c0b073e4ccc56890091812551e31390c2822b04545e647058f9645d4592889d111e1c14605872120123022a97c43d0be11c161cf86bb249643443828bfd0c8a4bb45d186730a9e587c5e65195873e492a848c821113a208c378946c8897169c2d083d72a05023e36386d917fa15cc4da89b30cae0e9c42a95b30476183422582952c1a023ca3a872d0d52068c19b832d058e)))) (q (q (ReplayFast.packedGroup 6 0x1dd43a580c50791522634c86a30d3e15d4349841d233551d64f485ad13f951a62b98575184230b42d68c34a8a71a64351833104fa4b52a1cd0c5232d4f8e9f18cd6a7ab08a415381ec82a3058c0a89196a7a31afcb8053c78c0e17d41538270a71355b46105363870633f29b0cc21267f075c542533d85aa3412985c63b0c7e2ee2974c2b5070a0b62973c72b24e14b463798d34a58317d4349816902d61bf294ec06d00ca1a6435086a30d3e1a4c0b38157233149c62b985750ba239be8868e6ea4cf05ac241525f9a1a34f41268c5ca42334346ac82d51945465634c86a10d461a7c349818b030a46628c3c5730aea01cc03885d4a2ab133453351098aea15dc88451078aea441a893d3d119e144362ba8dcb220f44142db85ab185544162b985752ace307a866c6a30d260be42b985751b9634346ac8ca305aa3772862c6990d460a0413f832ea16f03c48cb508b84e6058c7c0d43919be33741dc8cda9eff15cc2bc82611efb08a40f64f738bfa181c1d293d503120a42739c1d714fd39be2b985751cde17447394e6f9cde3dcc39482c90ae6306c2bc800514fe07c40eb8cfb068a04527bdc237056a0efc1da965b231d39be5748f7d1cde39cc1ca87289ce715cc60d85751ce6309a7b9cf730ae6306c2ba8c271ef63dfc7c05075856a08dc0eb918f23020b62821c6050ae617d42bb84231fb712241f94f7f8ae6306c2ba8c27022a16b47bf8005072a44527c0c573183615d46138f7d0ba204542d685731836181c2fa8f8127962ba468581d714fe09c40ba8dbe9f030e547bfc72525193df67b98573183615d46138f7b822a16b42e88d6a9ee70dfc1c08a7f000a30ca046c0f9011939ce08a85ad1b9539be2b985750ba1386e21583629bbb2bb456e85ad15c535ce21491269863184c85e459ba23642c42cd4c2f83ce023a611cec51fce157c7fd4c179e823ee41db8ec4981722d44e488b3137d30263588545206e4e22601ce0f09363f3a5fecfeb1fb6125c70d4bf59f9a3c3c2ca85d91fd12f9632a844509852f2e32580510096111488648818d6622025ddc6452e312ea632786c52c99129632585f9094a19ea5c2c41f085212e2382d0f10e0a575a5b6c6130c7a1ac45b68b85075a0ebc9b04b8596da184c31e86b1275e4b045d4889a96db184cb1b86e0898313047e34ae58a92153c5e54ad18d664da24b2c96712ca00ba42ec3bd076e3df2391c051291114be31a86fc822b14bc618885d17ca1aec568850b022a30bc3918db916da3fcc44c88970a4a21a439e954f1cfd045642e8be50a7214bc61886bb220e305c2b5811515ca0ad4434889916d90456297811496db2b442978c3110ba2f94856855717752b462978c31011e1524285872b1fed14be5c28ad10e5a2db409d885d17ca112429a85590a5d2e1642e8be50ab22e140478ad116da04ec42e8be50a162ff45e6c48f0a8e131c2718fde96db2db4568885d17ca2fd45e68bfd9776113c29785390e592f36047854717992fd642e855917c92f362858e7a97470e747d84b6d90ba051c5f24b3d898e3f9a568c85d12fa2f9253dc1f52209297e21e86e522aa0f4242ec08f14be2174618854514f614ec5c29031104222748ca4a7b90ba297c5688a7b164b1caca734ad1811e21746188545232a21746188a5f15a204545724ad1912e409c531c39f26652176531885d170a40c48768827164a2cf404797212cb121765928b3d14be14ecaf8885d2b66142c7c7839715a229ec57282b50d8e207c40e91612252308ca5d87ef2a0a4bb437683eb0b5249d460b4b2594c6297c592853b05721b0c2858db11fde1f744108ad0964b023c5318a5f0dae2e14818881d104643b423486f1104e1b0c285850123ae0fdc60b917514f60e5cb9085610ac62eec26281b50caa156c25c92bb0c160df4adb8ae494c715040474a5f811e150452f8ae5185e1cb41c58a630dc622148768ad12351298e618839f1649297e52f8a7b185e2db45318c2f14be29ec5b6839b070e08dc31086e3110a43b45689307184641c45dd871d8caa1cb438e4b6d870e08dc59286e3110a43b4701837105724124b2c8b3c964b30c484a924a94bf0e4452f8c2f07021cb43718f9d110a43b4805924b18622b462ad96471775297e1cf839d0e5a297c6184a63873e30c252fc855167926d6159833b299926b635d960290ff051c297485d87020df461795f115c90de62a7960324e20de444b85e90e15211e22292e88faf4344858885c8f73171452f4705883a101a345c5a910d50f4635f918681471b6cb3f8532811f0f441b48c090146023c5e6872d2d0619248bc8b2486d3023c5e6853906d22b4453095f1072a11cc5318b6d277a17e4313823717ea300c2b58147086a14bc5d185590c7e4cf4605889b21590da6345836916da0b240478bcd0a721c145318397277e2c4491780a708460fc4016823b25951c16382836916da0f4499983830f921bc48bf8849113e1ee4605872118061f5ca888bf48faf08dc0478bcd089218cc29c829d26ba095c0e78097213212242d4933e8f73023c5e696d924951c161b48b6d011e2f341e8870514c64ccc30b86f11806227c3908c0b2db24652382c36916da023c5e6839720790da60478bcd0a721a2c1b486230c36298c9df8bf48d17023c5e6839d073e2c942e58c0a86d30ad41b48a6306fa) (q (ReplayFast.packedGroup 6 0x34e2973c07700f20d42950d2a11b25315e62b82ab260a4f5a963cdb70832368a23cc5730aee11e2950cda90b2a346a870cd012892345a62bcc5721c21c9a8b3c5750af24e8a870d0e1055617d4379847306a5315e62b8dbaa1c343846dd82ab0d4615cc2bc869306a61c9c00292c725421c9c15583530bea1a4c37e813105d605c4abd952922cd438609c82ab25cd315e09c90e118ae0aac2fe85f52af619f2950c2ab254204e4973d49306b136fe0b98dbea543315c6db50e18af215cc870822b03da001462b92a10e4a372a950c5790ae6438411581ed000a4f2c17292a10e524b9c1c08d6ca5cf15cc2ba9388a54315cc2ba8c27183616b408a50e18e56438289ec22f2ab944166e58d910afe3432871d3e319e1438662b85731b963644686857f220a306a739cc1b1ce62ba2866c5730aea10ac9fc4c578aea0aac11985732542175a60acb01016a2e322b4d27521c64cca155c2ab25ce17d43498c150ad21bdc37a816d219915a660a8c57278a438462b8c15278a15cc9738673055600142b486f30a76359489e91a706fe29022b4c2ab000a15cc2bb948318ae18142fa8473090615a46c553c58bfa17d4973867f1b6e10a428a8139026e449a60acc570556001497386050ae617d43498f7d182a19d433c94cd14e2469c9e28a40a99b342c2b99513299a307c0eb8aeca99b15cca668add068a36dcb578d54a99b075ca6655139a161a8c2fa869308e60e546b582fb04a205c462d54cd8c0a17d434991a715564f166db921b29de167a60acc57055617d434986f50a763052921c42d1af530562bb857307e617d41558005218636442b4c5750ad20f945c68a4117062aac35993268ad315a42b98575182a307c56e86b326a94386216924306c543362fe85f50cfa1a049e48ddd8466386a6bdc23106c527462b9857513a229c262bc2ab1af6315c6ee850b1b6537760028f7d0d4615cc2ba869302ea05c417d8ddd19125abc6b2913d071227427b9c5f50d261bdc0ba86f498af0aac0028d7b1efa4b9c2fa869318ae19e437b86f5218605840b98f73222604b4030806929993dce2d490cc98af0aac2b9857718ae0fcc30285f521c1315e30285730bea15d42438c57278a2dea62bc2ab25ce16a42fa85fd0cf600146bd8f7d0ae615d47b98c570de6538c89e89d10afe0944626513d86fe29c262bcc571b4a11846c54f7d8ae615e47be4d7b8b520aac97385fd0bea19f46bd95132a5e15d4155800513a215cc2fa857908e644f2a97c6f32a5315d400289d10ae615dc29d93c507e60f946978c4d049e3572a89c5f505561a4c2fe85a925ce19fc33e8d7b2a261bf42ba800513a215cc2bc8395227b37740f8913caa2715cc2ba85770de611ec9e2816b07e60f946978ce325a30ef46ae4d7b85564b9c2d485f50bfa19f400286a30ae61a4c538951325a235ec379816b02e20dfc7c082fb2d5e35926bdd51325a20aac2fa86930dfa05a469a8ced076e0e946bd55138ae60aac00286990d4615e40f6906f03e208ac197833303160e547c052d18bfa17d42d492e7055619f48b3c0050ae629c48b38cf91882093c67e86f31a0d459e002857314e2459c622824b18921bcc62b5167849a09449688d2a9ee7340c62084611a010aae3938f730556372a7b9cf7325ce15cc2ba82330bae10b48b394eda83e36ea8b3c2331c3617f42fa9166a9d309941cc54e3989235742308d60a99b1a6435086a30d3e1a4c8cc827f29730a0419b48c7a2e6231a89ec1d71a0d422e61f8cdb049a335a7b9cf73227a3e0484593cd82ea4f32845d08b0d461a4c7b9913d198e0be47c086070bea52861388398998f3e040b993cc9987330c663824d187950e635086070d4617d42bc857704e205bc04f815d252544f67b982ab25ce44f4a1c5469813e09d2a1cd43919e219d46795439a8d20eec6aa94338cea356289ed2e7054e422ca1986a30d260e6445882f902b2042c0b794389ee7422c9738f73054e44f4a45c6a30d260e64a3ac16505f144f69738f73054e422c15586a30d260bd489e838128d335ac33a8d6ca27b15cc542913d15dd4f561c0936386fe2a129b0cd2919f60934623513da6c24d8a845d2e7211650549ed8d24a1174b9c2b9857927aa422a895cc6518da0eec637508b8d461a4c89582f70556181c2b985f50af244f484594b4a27b355469c83b91ad544ae97385fd0ae617d42bc8f7f072252d4b8349e78ae615e401e8229227a07b22dac55f07890aae2d492e71a4a0aac3938dba855715cc4f392e70b5216d4a29812f28d251d4155912aa8eb17f42fa842928e951a615492e693cf4b9c6ce82a90aea4b9c2d485b513ce3674a34943328a652842fe85f50e4e19ec8668dbb01ca04a4a4554a19efe0e043938d6ca8eb1c9c33d4d9d9b3a4b9a4f3c9e70b5a27e29e2d693171936762d48d258bea17f4b834cbf871e45b24e8ca830b5a29e22dac5a90bea4b9c2fe970728d21c9c2da857528ea4b9c2d485f50bfa19ec072822f197e27446b64cbf9efe34342bf8d9113ab108c9eb49d1a5ce16a42fa85fd0cf61a8c2b985750d260dec1c58ddd069e26ac03d84291b7516d697385a90bea17f4393867b045e0a5ca3482ff0ae615d44e889d5182a307c2d985b5291236742ca8d25064609fc65f93c5190229c480488910e820e3419c8d6d2566328c075811d0226) (ReplayFast.packedGroup 6 0x1cec8a08797048a07ec67d8d8f0b2a361494890e1883e36226dfc5730aea10348538dbf1b1d429e2068413214b4a446c247c18d461a4c7bf82f728291e362b98575283e3642197c40d1af645aa168c211220e34040e0912b1a5e429c1688ce30f2e0d2c0fc42d18f1a0cbc3e090a719c6429463980c3189a0b44893434b86120c0c659818b1add0b468538ce3220e340402a821105a20eb41a58d6f0612062c65950a5a14e338c3c6832f0f82441c680805504220a046b78303075a0d2c6ae82d502ca3252197d1071a0207d41a2833f21c2429494d8cb3053634bc1978ce3214f0ed406294351add0cbe19c86990d46062463980c91b0e429c0c5832ea20f441c697912b81a203341dc8ce3189a449e0b48d5ca20f15cc2bc8f7f252e357462683bb075a030c6718d6f031e31ca852c33903ea044496a833f068a084468090e103824a6c0fc824505361e746978777214a338c8538d87019e313485c80c918e542e630285f524ce41a2853c5730aea53446c785ad0b6e364433c8b34a14b0eec0658d5d192631340b78c949b7f08c433a85d49b3b048c0844d819efa091404c4d29a2ce39bc6a38d25877e34ba663c0c501a231aa65fc6070bea51a2658d437287e350a0a8c03b02a1315e2d685ab022927462fe86072261212e33090a526550aae6aa83031a45089e425839d044e27443934227855627445a3884b044e315c93882a7145e3df41c68d591ada0ed4a458cf293a3089c62b800513a233ec6ac85f50d261bd437b884b076a05b467949d193a2089c0028f7d055628bc42585731666315c6aa8d0b075a075c6928d6a93a30aac2ba8b3b0ae632fc5994227855615d459d85731666212c62b8227197e35541d98d38844f212c1cd82ab0bfa181c113828c9097315c2fa869313a2331c65893c91ada212c0b686f49097315c155884b13a2331c6588d6d279215cc59986a30d262d1c69485a91ab2460c44691612a5a073ca3a9562998f2744155884b0bea1a4c1bd86f707022d1a658c9d1196235ec2168dba93a30aac2ba884b167615cc5998cb10b5227441bd8d81168e18648c1888d1092331c14b867528622d02663c6070bea0aac2b9884b166636045a38cb10b5227441bd9183111a4584a9681cf198e09c462b81692799331e155857310962ccc6c08b47196216a44e8837b230622348b0952d039e315c3518693145e33ec93a8a9905f205946634d819962001442582ab145e27442d48575167615cc5998b450d664c9c6924cfb8cea42e24e8ccb10556212c2b98b3318ae1a8c2bc869313a22d1c0028a2f296a0bd454c951322d927462d482ab0aea2cec2b98b332dfa073c4e882970cea2d0431d90a699630aac2ba884b167615cc5998cb1197f16b45a24cb18556212c4908573166632c45a38005145e32fc67d8d0b03ae34961ca8a9899f700142b985791efe34940f84cbf98ae355435186931ad6544c1dc938905e932c6155884b0ae62ccc658837b230622348b0952d039e36fc15585731666315c351869327a6457454c4cb1870235aa4e8c2ab0ae62ccc62b86070d4617d4349826f05ea28bc65f8a989097212c4e88cb11b3a49c41538f7f18ae1a8c349839905f205640b7810b1162360467d940e9cdf15d42bc8223041136764e8872699f72814b2b88c8996327444258c57055617f430386a3229632c46a88d9d19f639bc147818f0e4e4f22737c2ab18ae15d48278227224e522c0c594389b3b27446ce4d51916223e2692c6070bfa452c35086a30aea15e42bb904f05e20a3c14680b90342066c9494cb1996227446948d250e4934a62fe85f50cfa39ba658c5a9196133ee2fe8607051a089c6bf4cb18592274442583990676181c2fe914b18ae0aac2fa8d451aaa4f6c1138271051e00e40d0943893a3212c1ca884b18ae32c469489d11aa217d434986f502da4f224e8c0050ae629c42ba8a7918ae15e40f88cfb13a239cc2d590b91aa9274662b9433000a315c4e88d549a5315cc0028c570af207c4658910d1a8a212c9e28d29220e44ac14b933aa257315c2fe85f50cfa35463798d50a20f15cc4eb89d30af200140f88c57055617f435086070d4615dc113910726c20a3c044816f02ba00bc0d08100a20f315ca194d298ae6001462b857903e233ec739829d1a5242e462b91071aa9443605a8aeca173461c93f4cb18556558a113c5750af2089c104484b98ae44346a18d5b109632c285bc171232d212e349800518ae0aac2fe86070d46558c17a884b1efa42e47c04cb1aa5254bc6588c571a864e8c0cb818b0342332c7c08cdf2256021413e80c51a2602b43af8791216e2bbca0a8cfd2cae4a6a85bc6a30ae615e434988b105ea0bdc94b90b6aa5f54a462b8d430556181c35185f50aea15e434983091a260824827906b05ea286cb2b8aeeaa53315c19d8d42a747013402793a2a21b4434a89d4cd000a0df41bf8a1aa99b0e04a49c37d15dd50c631d8660a7f332ac65e85951969443615585750d26315c35182f5209e17f430385730af24fe40328063009607b41478005054e42344f9872522194fe61c093f918ae1a8c34982f705ea17d41bf9431000a1bf47be81671f0150c662b86a311621a4c98f90af0c0a181c542809f28614fe662b86a311621a4c17b80f327c7051485753c58676075c67d53a399620c2468953899efa))) (q (ReplayFast.packedGroup 6 0x31cc0c695b1010a05046c6870522a10d2e2ea8d010256333c076805b1a8e049404581090ed61d5c697834b189a0934193434b9a5e016c6a38169069517560958ccf01da016c6a38125011604243b58757020615cc2bc87c103e234bc1228327189a09ac1a5c3b91ab90c9e04080cd0131022e0958ccf00b6351c0458125020600cc2b9857905aa0b4c6808d5d0f824f6c0f8907704d634bc6c782451a2e31340668047282e1d548538748825704ac6df8ce28257016c6a383b5077e35bc697827d02a2345a045c5730aea082c10f821b1b1e34bc33b842b0ba9016e02d808b19c604ac6c58d2f02c24b42168cf551ab902c610e92f2811736fc095405b8256016c3b385730af202c4626803901164a5c0ae8d011aba0b5c0a98ce30246042407480eb215e013465940b18162016c6cf8cfb064e31cc03f82d101310c9e67d834b0256016c3b383271b02338c091810901d606546594d818d461a4c09a9053222533ee09580cb0186338c0c18c72869704ac16493cb1a020b5c6ae834b01960554671434b859204ac02d8d9f0696026403f8c73033a3634889812d0ec3441c659434b81620b4612282d0825704ac02d8ccf01da02c43b38109023a3624a308cb28257016c6cf8ccf025631343b0834b1a5d1d860668d81282d0d2e1a58ce3059204d4889434b999e04ac62680b100b6367ca0c82451b0234bc168c22f01ca0abc33c8d908257333c07682d10162016c3b3812b19c6048c08482c9279634048b6834b042a086469790cd1b1d0b4602382d122ce345a095c7611a5e04ac89380ed00b61d9c08482c905ae4f2c680412b826a02c406f803900b61e3c08e8d89196610a4832812b1a2e08ac68081691aba092ca104761816200e4076805b0ece08bc3b08109023a3624659842902551d862bc8573252e340416b9126869702c466780ed00b61d9c671812302120b249e58d0105ae35741a58d2f106a19e47b994e88697338c0918ccf006603443a4875f221200e405881030d421a8c2bc8577009602240178101025a43746c440b180b61e3c01980b11a2e011c4f3834b1a5e083c85c8ce30246361c67d87610e921d7c3d683bd048a36046ae8c4d0c0a17d42cf815d20d2333c884d44318e542e61a58d2f00b61e3c0588d1713ce367c85c8c4d02d6362a85ccd81282e333c6dfc1571b1536062b98579048a09349628d008697016c3c780b11a2e279c6cf834b18e642e4626807f1b02338c04c82451efa36fc6804d81869631cc85c8c4d00fe016c3c780b11a2e279c02387611b0e367c01981231b023404a4a820d0e921e143af80af098e06ea85cc34b18e6016c3c780b11a2e279c0238761006615cc2bc92971a02083485c815d199e02140b48ce30246526285cc5790ae64a5c680834b045e02c468b805b0f1e1d9c08185fd0c0e1a8c3498d5d05f60b5ca1082452172022c66780ed0212047465982fd052942e630285f52b3a120c0af816b199e338c6cec0ed1b391e3630285f504ca05d42419068869702c468b805b0f1e279c19387610f1a338c091834a9eab05846c5434b9a0208341408d6f06960bfc1868cb3025a55ea193c04b045e016c6cf85730af200f49e581ed252e0b241228c4d064e505c08e8ccf011a32ca3c6c05b0f1e02c468b8d010f1a31346dfcdbf1aba0944a104dbf82da362a3c6c16921721e346ae49e79b0e15cc2bc80d50192033c0698d2f18e631346718169252e42e46ae8d010f1b0914a1040b18ec2361c05880d5019234bc13f8c728ec3103489540b18162459c1918cb3023a0b4417f80330e961dd464940b18ae615e43c687750ec2279c697827f18e651f40588c4d091e125c94b8d851a02442410c8d8e93cf459c18e8d6f0ae60854680907705ca0ebc6ae405b8ee2016c3c6cdbf22cd016e0198d17008e016c4f38cb3023a1e348b68745230e3d546c35187a30e10a46c44f5581aa034c6978f5519c5461e8e98d88a2db15d42bb840d225637746c784132283101c6c2512b8ae615d48a049e7a256279c697515d818651f2895d12b1ade17f4303829703420a3a8a0d46722d544ae1cd85fd0c0e279c1464cfb8ae615d432d865d0ba2363a4f3c12d2af6016e68b8cfb05fe1e642b9857513ce016c0918ce31b124bec6c294851b1e10b4a3349e7863e35bc17f8799006615cc2bc878d13ce363c853830303f20704680803d27960b946ae912b18e6031c0619140a25701340468361199d279e4f3812d009a0bfc0238799225608cc2b98579007a01ec70d840d1b0e1d1406780d52283313494b8d2e8f1b083c1098d2f0f1a363a4f3c12d009a15cc2ba80732282083410782131a0234bc6c789e723a145060608073008e15cc2ba8745214e519c6c7512ba91e340267dc2ff0ee233ea883c5750aee13fc6c497311b0936fe19182ff19f7324c6594303808e084c3a242d1808e011468b83231965054667d82d1024e04846718cb3009a03c40c4815085a30b441818dbf0422011c2b9857906963df494b8245189a00c43a2873b1b3e1e5c0fc800d01310d2e0238d01282207048e343039b7e33ec01d8211008e181430385730af20c241818cb31ade013407890af069606840cb809519c631cc6679297024e441ca219411248d36fe6df8d90a20f0314a1a4cfb86721f0464a8d0105aa070409294070422011c1688d911b7e) (q (ReplayFast.packedGroup 6 0x32e43ac812b0f9e05cc65f84d50cb619741578d3286070c0c6ca832701e6001c6d984791b46034c6db941d193600cc9798784864f001c2b993b100160ce423f8a4918aa03cc0038db308f2368c06992c7189a0c9c22c93d718e23354642947298e3001c6d98479258e11fc62a800b06722924626832708b203cc6d180d30ae615e403c815b283a1d146cf809d048a07b4682825102c23592631d49d0e891e163c281bb01e5292601980350062292461c4c4d93aa0c8c9f0447f800e36cc2b985772811002e0038db3001615cc2bb83f308fe31525d7c65b055d002e0798363000e36cc23c92c70ae636dc5d78c9b1a9a002c9d88d948017087c07980cb0062001c02492f30eaa00c43a287670ae615e42bb93d707e601e422c809b10ee002c122810903da4cf2181c303000d2ebe07980cb00620d8c0038db30ae615dc1f993b108b2056c66a808101361d545d792f31b292ebe10f8d4c94933104a028c468257013409549e781a2032c62249d58092011c68c4327864e001a3c7c1a3066d0d8e0938d4c8313451ca21418381a650ba079c007031203cc1b193d70306058c821440d8cf21cb20c1c03f27ae060c82143638312001c079816706c50d2e2ba94290696315c2db8ade86c7012c01f85790aee0d8c05c802e81e70624079800718f6055c0b5816d27ae318c637929d03160d846384189800e53bc67541838af215dc0258089005e1a843518189030604021b1c04b0d421a8c398818902010d2e2ba93f3285107662fe85730bea15d42e88d7b0d0103ce0038363081a001c9eb84230aea123c83c80f303b215dc2b9806507e602ac003834b007e1a6435086a30d3e1a4c398818d2332040405090ae8ec70e8c11346eb872207b2206c575091e41e467284970dd50d8e003857306c610349d88ce4881b001c4ea840c8e63050c9f1440d800e15cc2bb94830ec602ac2fe86050ae615d418184bd1b361034193845902a6029c0b492c119a2357c3c78731176e0e1c524478f975e0e1c5234731883203242d5873109a5103620683268ec715cc9d88d9286c7001c1b187628697058c0b3834a8ec72754a778da28ec31e743b1449b8ae615d424d46eb93aa339a24dc67721190c8e191916686c7001c1b18ced019215cc2bb83f308b211fc96d8c3e86c7001c30283f70bfa02ac26284bd0ae615dc1b183f3081b53bc22c94f318a90d8e30286a30ae615e4349816b258205a40b18d67193a0c9c90592c90ae615e40f88d0705ae2ae41c38a0a869718142b985f50aee3f6a193c5730aee0fca181c57327610b462a4914e83b3369c24b8d9882a336d46ca84ff1971051602680f9064d03ce24c849b1b25026696e809880b7018c0328362801f05440474007801e001c64a803b0c0a181c02d804d01e206340cc81a5034642bc6718d6f012a05bc1d88d5c80b732cc079805b199d03ce0078007192a00ec0798145033e2744857405b800e325402d81671b15016e671805b1b150656025925080b7047c0778007192a05cc0b88d5d189a016ca0c87550ee61e4408982ff06fa0eec6948d471a2e501494d8d0082a315cc2ba93e8825703c485740d58ce61742007c00f1b15022e09990dc801f36343b0808b19c6001c64a800f02e635741de83b119f634ba007c007192a03c401d804d001e42da045c00702ce325202dc24504a2093c6808f7d1a5d003e003815b1929001e003805b1a8e040c10d82171a5e1f0468040078116361c02d8d47024a001c65980eb025631340a881090ed6003c3c980d513ce34bc68b94531cdd054602d8d470ae615e416482d505a634046ae826b03e104ae0038cb301d601140458d8700b6351c0928103006615cc2bc80cf001e042416482d51a021f049ed81f11a5e363c8b58194801f01146c3805b1a8e049401985750aee1dac3a5840d08224502003c08b1b0e016c6a3812500660134095834b0ed605440038c7300861d143c783031a020b54a268109199e03a400781d9064e313412882d0864f15e42bb80391a810c0e0458d8702a204ac02d8d47024a001c639834b0ed6040c351869306060b2417b810901da3d54667430380b6040c3e08d2f0086351c09280330ae615e49ed81f11b1e065612293fe800f022c6c3815106961dac095804d00b6351c09280330ae615e40ca8d2f000e340401e808d199e03b408482c905a641dc9ed81f11aba345c6c7824504d60c0c6268d9f064d001e1a5876b032a34bc0458d8702a204ac026805b1a8e049401982d5289a04246678007001e02343a280390f1e313412681d8832b016c6a381030f823404a268195199d054602d8d4701aa03246978c7302a21baa1a5c08b1b0e1e4c1a580d50192279c6978c730dd709fc68b434b8116361c095805b1a8e0494019874b0092361487080330116361c095805b1a8e04943a58049214904ae20684112149022e02d8d47024a040c35186930256333c076808b05920be408487c10eca34bc3ad834b0dd631ca1a5c05b02061a8c349808b05f21f046978d47077e0ecc671818f1add022e02d8d470696338c692834b19c6016c6a38d81011631ca6c0c3b519f70a046b7408b8696338c0958ccf01da016c6a38125011604243abc7650eb617560629442869704ac66780ed00b6351c092808b02121d943bd85fd0c0a15d42bb834b02a2345c7379453218a) (ReplayFast.packedGroup 6 0xe54079412b8f9a4cca080c39701d103ce14282bf135503a611d86352835016629f95b30096014402c80e912f640141d2808c81d314fcad980590a8e26f2063c04f009a1a9434d8336811b013c025860b0c020a5202cc53f00b20e949cb85530a9e051c4ac405980a2013c025853f0cb240e4af540578062010c9f740538c364d3a008c00d0022014c653816b19750156253830280a70044006805302c605c4676405380220034029815302be33b2029c057002200e400680550182001c1ee86a10d4615cc2bc810100a601646438c6501d603240638ce719b610a494b814501d2335c8718cd9011a05d466f82d702121db4a24408d801a33b202cc6a10d46040402b8011026e05ac02c80c921ba369202cc05302d631ea02bc01100ae05ac6d94057801a33aa029c0390af215dc0ca4011802203340298d3300a60044061805704fe31e202bc05900ae014c00880c3001a33ac09a808d2af6118c640408d8d3217f43038679227a0014a0996250e51016602b8053011a514c7378145291201647be800501ab10346dd408da8a639bc65c8d4d0612347202cc0070ae615d468292ab00b236da02bc0530022033c6d14053a7fa015c00880c3019e014c63b800d19ce17f430281910971015e0298011019e033469880c318ee09fc0068ce70d321a8c02b8079085a107c950808d031e0cdc190408d8022033c0668d31018631dc13f8d1b196e001c1ee86050bea121c2b985751a92514c1848b2b07ca2be202bc27f0aea15dc202805680b315fc59540579b2632dc2fe8607282613fc6d34053a9e210a400880cd018600340608c6519b6014c25684e90cf233ca029c089001a339465384ff19dd00460088c4f001a30fc0298191186e0324a448c5080a7004462786050aea15dca4490f10815004661d84ff001a30fc62c8011032230da008c0c918a2003461f94f118a90036065800d281600440458c548023003406580111876502c0628c3701aa09fc621814518b60224627859500a6012c06086a30aea1a4c61c8c55085244943e08c4705f2514c62082d506122a42008c0cb001a0354a05814518b6031461b827f18860224627859500a6012c046801080a7001c2b98575007a26fc2bf8c408023004401d812b001a032c06280b9186d0046065800d187a03540628c3704fe310ca05814518b6022462785950096001c34c85fd0ae615d4b608f7f188215fc00889bf050242bc62581a3022e1c7c3b18b2a8023003406580d5018a30dc13f8c4318820704003940b028a316c61c80ed0112313c1e68053006e01f400887370fd21dfc0d1945d0282153462c400d81a6003406a800703060f743c68d6105020ec46ba400d818a003463c80c5001a522463a800701aa051463f85790ae64a5c633857f007203042ba842900ae31840748c690b2a270c892945318da0c245954057885203cc00380c5001a522463a83cd01aa051463f85790ae64a5c633857f00720304026812f224a01ec636822318d2165402b87e12cc611640a740578382016402b879d0f2a20940fe9449067a170a079c0c5001a522406a85790ae64a5c633803901e65184062800d18f103ce24780c518ea03cc2148c7881e7031406a814518fe31e40628c61000e15fc06a8057018215cc2ba80e918d251742ca87e713861e7489292df18d903a60278e6f224a514a044c4a906050036006804b007202240a190ae801b012c01c8089215e035413f81450af215cc94b80530d3203cc05f828105560c0c07481a3001a589467f839f044d03a607480070c0a1a843518ca5020232a46558cb527f205c40e083cd261e14c40fd8798860715d42bb94b0801b001c155857f0112035401c827f0d321a8435185730aea1a4c09581a301465894a448227001a327c6458327192d003604486992c4a089c35186930d42028c003857f009600e485780e904fe15cc2ba800d05ae0c0c6b48d131abe0c9e2a7859517a50c0e003857f011209fc02c80c102ea0994054845906061f843ce8d1f1b2e07049874303800e0f9c1e68d96801b015402b81090eca1dac3bd8793289207746628d21001a153c0a042ab81aa022414080f3009600e485780e904fe05142bc8573252e015402b8cbd1a46342c6bf812b1942372c33c830302121d943b587970f26523c94d82ab048a44f2181cca10af215cc94b8d0b05ae4f4c41a8d6a83f7001c01b85730aea07042bf8733027e2f4a0a2c42b093503ce06a8089009600e485786a10d460444080828101e603a406a827f009601540608113028a0c341848d45045e04c46b98d78828b34541828d111a3a08bca4640f381aa0a040b7804b04fe15e42b9929700ae1ddc3ce80f3028a34541d88d12828b15e42b992970072015c060830d061233fc6a281c1045e433409881fb00f635fc20e85951ae103ce3ce80f3076233fca478d1481e7344ca478cfc81ab034406986a10d46331c4f38d310096022401c90af01aa044469a815f02e2040206accad028a1a8c34986990d42068c0518d3508f641a4002853c801715cc2ba80d4800f001ca778007084e15cc2bc800b01e6082c6db8303043a4f2c0f68d3305ca001494b90450e5a36ea181cdb704323412079c00b000e36cc23c92c701e600fc2b985771b4636dc069832706065024a0293d707e631540ad807300f2116466a878728e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c2b6881d05960cc64048469061b13d45ae850480af01ac034806700da016402b89890d6a0c3202bc06b00d2019c03680590c8600ec01c803d007e0fec6f18eed1c663ef472c88151c12047464984170432015c3ba42ab80da01a42888153002a079c35a82ab0a7e156c2ac8903120e0c36380881d101211a441b84f50a0a403c5ae42ab80d601a41ac83ab00ce00640369625260e1a7482584070d56005c4658903068a151c7b34153816a005200bc0bf20724dc200ac013061a01a40338015003201ac03682ab1232005c4d98331075602fcb16855b023206c42038be502a50c362138855123201a400c806d075646a40cc85590a22204c2ad89931366277c203896907f60c3452f442780d201b428880b510aa006403683ab2352204c2ad8407122610b44814405abde3f0a009c013080a023c0f3840590aa01a400c806d0a2a10142138403016a240c216891308ff1b14a5d442d87f63f5a213c4050f7a215405a89070a82156c7fb440590aa195c48c8427080a5a0c4fa442792d2215448c806700da109c8ba88bf22e6045427484cb1fc5109e3e588210e0225f44c9430d9cb20c347d1401380260aac48c89b30662005c32b872d080b04dc4e4856b05721b0cac29619128a22fc2229264866325a400b806900ce01b428a84e906610cf62a390aa8663005c08a84cb073a0eac7d442ab802e0454034806700d601b415589f5026e176c4e4851513664bb44ef85ab277613a44b484cb1fc10aae155801780d2019c035806d22e61c8445f89f5070246cc445965708d2246402c801713be4eec4b483218d7e050e1fd8500802700f401f801322e61c840f3814308f202d44529009111620dc19088ff0d6a41b4807890f2b32232a190c039007e18a48e68039007e229448190090c42223c2b3873f120e112424385472d09050e0f3806900da1454390917300ce00f401f806b074e016400b83210c52050c4f1856d0d660cc415f8779116227342eb83390b5a1014369433191860dfc034806b06610c86034806d0a2a00f401f806b0642230c4f1894906fe1acc9b489cd0c4a1de4198c35b073223cc1a28f4a86430c841984017874e56cc9769003040e005c33a84b48663468480488a88643079c445888f106e1cfc2b181b506420afcb5488b0864300ec01c839902ed050e363806b00d2019c0368059074e56cc8b98657007200f401f8629239a005c190858d0ef25ae40a1835b0d2e068c1984321807200fc19086df110a223c876873f0ac2131424384810862148c28c89891f0a26120a1c629007200fc33986752292121a00bc0192a09004e0348067007200fc035806d067a02d448b95b3074e016428a81e7084e04dc4f58013127e050c317900320be419c2434013802a004c00b801922be47cc4c6855512c9109e05a891700d601b42ed89c525da15ac4ec86b30b5a1b3c202ce7d1f6621d41b58866867b079c03480670072006401f806b00da0cf440e888b29c210142ec85db0af604dc1f995b300b2400c6bb905f133240c428c894908625992202c33d1116538442d882b00d201b428a84050b6e39f47f88427085911e605a891c885b00e46f6803d1dee00ec71e806900d61cb41ac86f31ed254940748f9305aa09444514427807237b4040803b1c7a03b401e8ef7007e3f14034806700d601b402c85630ac2048ca3b87550ed20424a2682c906b63da2202c6d900ce00e401e803f00da0fcc97684050c1e185430b858d126e22d44e6800501d24c4437984e90901101601c803d080a04dc4df8c0b0b5e18ec11d86352cd21982202c06b00da278c4e686b326f6050c2668948867b20dc1f3833d2bda16dc15583f3816a243c09b891c87cf1acc2d786ce867b0cf4af685a90b6e4bb44df813713c50cf6035806900ce01b402c86130dbe223c39f8561099a57b4035806d0b5216dc97689bf028624ea193c2bf11610c8630c862111690aae36e872c83f7248405a89f8832b10c4a93409980fe030c04c947c830708dc8c74153817e196427590f10bf2182c0aa829128360aba0a1c03d007e18bc0ca405980b201ec01c803f0a7e56cc0a1815303f647340c18039007e47342a4855312b507ee4a88549125d054e02c807b0286054c00c853f2b6607ec4a8854f0aa624a4492972b0642101a0fdc05900f614fcad982ab03f6060c29f855328ae255a155c3a500b201ec00c853f017e1114382820705550c862ed92ec82c749d41c1917082a7016403d814302a615246174153807200f401f853f2b66254431796b90b1a27e40a985d9239a060a0a9c697074a28e20a1c3a500b201ec00c853f05da51ac0a98163028602fc227870525da081c2e282aba6e20a2c0fec23b055d050e00c95050a7e56cc0c1813708b20e9400b8019007a00fc2a9896112de19040a1896522e61894a9888ab2d7216344b488d50b5216648154143873e050a0fdc54f0a9a25da0b1c53f2b6607f40b189a0832b17642c6415380b201ec29f95b302a606540fd81fd8a92153c4bf41fb8a7e016403d81530032101cb95853f2b66016403d8153032a154c4af83e512c200fc28889690bae16b47e241958032101c29f816313425cac0c1c9770a8e26e20b1c5411371054e1d280190a7e4bb43299003040e541489780bf26e243c4145823b0cee0aba0a1c61321a904de35496d4826b) (ReplayFast.packedGroup 6 0x3a419f80e9007a0054b18918282030054804803a807b00ec009801501d21ac4034806700d601b4804888b110a20dc805810100b24c8c88d91dd007a00fc97689d9137e18942c6410180260054074803b2012222c41b86b10202589c01e803f121e245c312858d0ef216a40a986d08203004c00a803b01e74024442863d227100ee00a80e9002600ec0798b6d0b5216bc45b92ed114a0e8484f40f38076004c07486b100d2019c01e803f00d601b445d80f3020222d42c687790b52171445188b7068a503436888a510e601649b9410180260054074806900ce01ac036810100b24a7a080c03b01d202d445240f3807622ec00a86250c5203cc83688a88077004c00a80e90dba1bfc034803f00d601b48b98725020200ec31b8631127e03cc2ed83e51ff216b44ec92ed06b2245c19f8f5a807745cc08080130dfe005436e8725047603a4358806900ce00e401e806b00da09c4a0d829706f600ec07985db23062214448900b0e82109c48b805925da446c4ec403b80d200ec01e803f00d6163491885a906b6239c1a28e2d0da2355c76d82cf2551040611d8013002a03a4358806900ce00e401e803f00d601b431e8613020209c4a0d829706f64caca7e94f9111a016442486610b5216dc2c683a1121d04068b98013002a03a4035806d0c6e18c42ed964100260054074893723422db444285af201626fc9c792ed121d03ce19e88b481d30054009806900ce01ac03680e9117e0e3480488852016380c079805928d903ce009801501d222fc310950b123103a600a8039007a08ec8b981150c2603a48d086e1128a0dec9cd40e9802a45cc08a8613002618f411d806900ce01ac036888d110a2124805938f1232016488d915b13be0e6ca86401581d204d40808135002a03a407981fb026e004c01c803d11c2228c468823b22e618dc13888e7052e05fa079c13501d2004c079837b072610e426a88a506720c9a09ac0e9002a004c01c803d007e27d44a488c3047645cc31b827113d60a5c09a88f3246227340bfc39f263504d600986ff01d2230c8b9872513ea01a403582c9080903a600980e913ea1ac4034806700d601b423c96bf073e01644799281057e22644588837244d03a600a83f3026a01ac03480e905920d6c0eb803d02fe0d141c48ed282ff00f41a28edb0de63b5a09ac0e90026251409a8993071200e401f8237056a0e7c1b895150f96045441091cd06d21c044b440e981d22514af888ec826b18cc01c803f026903a607480f311a2004c358806900ce00ec01c806b00da10e41cf88cb00b21c1c44b9027245604ec29d817e81d3004c358806900ce01ac03684c111a210e41cf88ff00b20afc38388b111320ce441b86d1239e03a2260c37b0c3a15ac11b84c1002610e431986b100d2019c01c803f00d601b4465839f0a760164383848b113610c4222884f0c8a2352260c0130a6a1aac4588339098114d621c8039007e0ac415f839f22f60dc448b86f1239a227c201c9030806079a26ac0130d62130435582b1073e4924b5d44c180260e7c035806900ce01b402c801309731ac425ad3930e0d0fce09b8015126e0fccaf888e087e704dc4e481fbad7e004a09ac4490a6a122a074c5a925da24ea00ac4b5026a04dc00a83f31391005609a8013007200f400a891903f622fc11d9173022a03a431a8271072618f41bd829728aa23b20fdc015026a0f94035806906b200f401f84b903f623b40eb8ed4897300ec01e84b8802b04d40098015016a4c9448b401587ca01ac034813506b200fc0369173002a229419f85151eb100560358069026a0d6401d803d002a12e61ca82f2802b0f94035806906b200e401e803f00da12e4465833f1daa376412682510a2a130400a44b9807a00fc0eb81531da904d6035806900ce01b402c8137002612e409a85550b861354035806900ce01b402c9031103a202440f916100261ac42b583e50c365ccc8de8581175621a42d482cf0b31170eb5f88d88b334bb44714555826e272447689932e66075c080c101117d12e609b801300d200fc0368101026a14e428a84b91f860f9426ad6bf11c112e601e803f139222fc47683e503ae3baa25ac4d500d601a4033806d0972016425a801313ea116437f8c2f0a2a126cb9a896f13d645cc461824d002a14f42ab87271fed005600a8ff30cf23ce226ac06900da004c37f80390a2a1c9c6f744b988f227d225ac9f508f227d422c801300d2019c01e803f00d601b402c84b5185e145477497351df20f9423089eb139a3bc4312905d0b1912d60348039007a01b428a8dd4895b278c45b88e3094f075cb7e449ba04240d45dd442787420cfc1e044038a962eea19ed173138903ce079952483f7054c476833b1231054e19f83451195015e309833c8027004c4fc81fb08060dec02b82c902a60ce41ca96451401015e02b806b00d2004c4fc88f9080b0d6c1a2806900da14547b5440380ae004c0fd80f311f20df447c89f900d201ac1ad83451e9d0aae0938e2a82a723e415f8d5080af004c0fd8069007a01b428a872b0e4e231c09b837f13a6015c37980f31dc2075c47c405793f201a4035813511f20d6c1a28f64803314dc7f74015807200fc202401382a60054009813b0cae01a4033801900d601b428882ab2b6601649dd91792a0a06740cc840303ce015c4ab89610d6a)) (q (ReplayFast.packedGroup 6 0x8dc1bf91750e861db2497c92f25712af6321934094e3108c27546878a96191430f8387046e437c37486872d3e2232537d1c12c8d20fe362883e94db0a142ba86c9266d29ae2b986310c1901ae11b806a94d3194c9324a5f899a198c8da885891e7012c47941c78452098415740af84be071c0f54001808a0a4c05780010e7529761cf922494a7431c1e1811f0a0929262b089370ac5291eb8f8549176528e632c97108f3b113c3ce92cd07b21c1251bc525035128962b686bf07f6219c40885008397072c1044a018dfe27e45004a11856a0ae454c4a018a9e29424fcc5490a82296a41cc4cd107127d62228651097927ae026804f0659279e413856293c715242a78abc93bf2b542a08ac893b31b0cb804839899229123e2d26310721f124e9c251139b15fc23c49c98abe3f8a356c5fb0be644c2168d15105a21ab45e849c58c964ea223cc47914e229b44e28439074a28924e2c9c914de271423c8a7114da1ac4ba3839f0c824c847268a69056254d24e4c47914e2272451b8a6d2be25afc50849c994da11e45388a5d0936291c4e48a530a72142c2a485571fdd272623c8a710d6227142a297150c8224bc81b8a69056221cca9a447f858207b223cca5d139229b423f870f0e2614fc2ac855b14a6291cb23881d08d211e45c88a6888ff46a423f855914a511fe52e91a90a7e11fc534855b148e190c2b483fb146e1cc440a84c5099616a48818a6a939356cc4e2ca25016a29b24dfc2b506fa0dc20b1c2b502c526e640188370b061b440e7833905e926ce53f9155148126ae4aa89f3099a26f24d0c615099a199a4ccc3e5234a4a22418cc5710624c7222ec63d046e0a741cf837f22721d3c969885708b9264e03b9234931b08b411982f893130ce417c49858c3e411c8d5497f835e4e9c0d9497d8a82457a4bbd64d13c125be15a928692d317142c44961979e40c45b74117840e045a4afc54117d9256e364888892af0f541f840f78a6203dc0874951845e08ac13649498c4e1924390867a928b1854424845d109d24fe06794728937152c24d493b8a7248b249bc0d30da61b3c2c69220925f179c2f291b6925303bc0a04925914615148ff4921aba6228a200c54b0e110b1e15f82f4822f1944a6c8401017e0e9414a824304820b1c01781172c2912a620e84a9297d24762a2924a9147151444e924a8e9f08dc31e829d0e9e5542443c42b09d51d860eb88a3104a1dd41db88870f5d07e62ea876103f10366222939901b2222425e49199dfa3bbc2ca8ec6922f58cc8fd94e09227193433d486b90d642c4856490fabb6531a185c30b0a09241e16e918104b1240e0f48ee291ff0e2c37148f9806a00dc2c247f9901258ca398c6bf07f6190c2a6843d0ff21272009c0130e6123ce0098d7291db004c8ca48e780265392391c0130e45238e0099258858f004c16348e18026446246cc01321052356009940091a3004cae048cb80263e5a463c01327390b0e00982c29187004c8924149802605220a6c013029922fe0098c8c9177004c8cc48b78026465a070c01301c121c60098870916b004c86b486d802621b2458c01320c922ae0099058805f004c017407b802601ea454d4410ded229622c8bcc91470dfc7bd43798d760de2421c63d2e191dde30e877686d313241b44825870641d2225c60108951f9e1c1923a8fc3186cac147cf8a92485a39bc11d0e6d080e32b82028f9b03b466447bd841a523a3cec5572e5504de39081368f330a14b0b478f850a4c7a348c28526710bd614282f485f70a1417d42f7850a0bda177c6910d261a5434782ee8f1b18a49bb47878d664dea3c2c62f1bb51dfe30092fe8ef31894b44477786fa54423bac2b52d6d0f2e31283ca8edb185c9ae476586fe45923b1c28526c91d66972855f228d1cde07581088a6b11842014203858a0ea412082030a6a0a52392c5ef0bda46da355c44f298d1a5e22294c68b8717cc2fc84bc8b3318b4239458d824e1b4a2c0d03126a63f022b4d1ab22a6217a25bc4b70966183217cc28505f11556142907e8a6b56cc363878e8a1f004c83d90f485c300c46314189818a0622112c22502620b841a844d5882a00dc06981270e89130601880c30e7512b6099947888f30fec95e44278d6a18fc1fd85af080b165c421849c8127004c04986770ba5100e065947287e7184435a95c4872718fc42487fb0992480a1c6c3a72a750da6219863f0939058e1c1823702c645dc1d98568867b0cf475983b31d450cf61df970a83df09b413981c703dd0c9e009804d22ad0c161828c92859f411c28e41fb82c23d020bfc1d71df1054eb7790850e0104de31386490cf904d621e908f0e0104061bf94dc81d30f947e340698d7601a2036c6bb0a92143a035c387210101a62a4870280cf0acc943403f8d7a0e04ac0403da01a1c2201dc63d0cc100e631e90b4802b40ac8ac87c4802700f4009801501d201a40338039007e01ac036813500b20404a95888520164c8c5dd803b0b524bb44ec8961239a41b449d403b80260054074806b00d2019c036813500b21ac4080888520161c1c1cd888b106e00f4a95856b0076091436e86d1067221a41589535116212b209ac03d002a00ec00980e90d6204d4804888b110a20dc805906d11fe04dc48b863d0b6e4ebcb2586d0826f00e401f91cd080504d601d8015071a) (q (ReplayFast.packedGroup 6 0x3cea467cd971bb6233a531c3451811233e96788cf14c615047c78fef1d7a0df41bf83bd07760ec450d8f391eca3ebc297822f033e51140bd4a639f1e0df41bf8ac908fa296a467d3bd119e18cc37e86fb0d1e0a14531839f1146205c40685450d761c1c44b8e09271a0c32531c39f0d7615243838899112e20dc7048ac5157e57b4a8385ad1581233e46792cf14c537b65ae84f494c74ef46f6839f114620842a286bb23561c1c44c8897204e298c4b78a091c170dfc7c748cf873e4ef423e86350df6196c6f68545114620848188545073e1aec3838897119e382615a837d246d233e4678aa69bdb37b41cf86bb0a921c1c44c88091c12119e15a837d08cd382689a8abe9bdb2d84b5f8a9c94c72a8453184789bb740f46ed8ded277a3e3c1bf814708f2290421a9737149d37b6297869508fa4ef471794511bda0df47c74ded95ba2aecb9b8aaa9bc7051c2984ddb8a920e7c35d8707113220240a3961102f537662668a468df71cac37d44b587760ec425a4c079a5e301a0a5c6410c42052a6eac24120c5373e39e90089b93051cb394dbf9d7a3fbc2af8fdc9b6b4e2c4944da787763daa6d2cda5075e0eb47464da59d360ee47484d9b87623ed26ccc6db21f91306a38875b0981365e3938ff29b2718ac86c400f801e4a326c8c0b51639363e5c484c7177d093616a824d141136369ee8b7683b317f42fa81d90cf524be2a2892e865b0e941964d8b8272444a6c4ce5b1cce16547254d878c96130a469c007082e103c6cd48cf8a8a1ac481b887309ce228c490873f11a6233c5244d85867e0d145444d81a40e30d26bfc6f1295935ee0258051097535e67b783b51f7121964108864890b18a4af940a58c52138405284850d0135de82b87009aeb40dc4134d738c3211e26b8d49525ba45726b7c65b1a91359e61e8eba9abf11142cf4d498ba6512c89085149a5f352469784cb16ad357639590ca9aaf09ec141860c9aa3167c29e4d49899a34ba6a3cc8108f1351604287589a83157c0dd4d3da0de0e4483b48ed848a0e623acc0d30eb1063e0c788ec8557048c1554c818c32320222ec61508b9130602184c09a730e048f24119824604623dcc6270f7134d6106919c9a63192c9a64bf58b222fd2287c9eb0a1d05263188148880b190c20242e181960b8246ac6db11a934be5d384c916e13276099947e8c133c9c37440e381c613a219ec33d0c11325e64e8c96925302144944d298cb24524a6348e1a2922382500ca0113f2299a5fec0b5145d2dce5b98bfc9a4b10e458942a5854a0a8c03d447f845211fa690c4512951300e308861708f111fe23f81f297fb508c5bb486f86fa2ae22c7d06910de02a2249c49318062ff20f0c1e10b1d347e10b82111d8d344e6898f0c9a3b184ca59932a9a37048c08f8e1e9a330b0c17d4d1787763d5a68ac0c50196373a689c3091cb5333e04c8e0e87ab0f542784489902621546674447890218cc8f18489088e0fc2685c6930d461a8445d4c858efa050263dcc7b1909341e32b92648a4b149429e41cba09e072c17c4cbd87663a3a23fc2f708fe0bca11ec23d10d932860789554992f325c6508ec904323c7a65accb51d712e7e64f8cbc8447088c0e542698bea181c13a425d84ba09a43064b67ac362e7cb0d84c916cd34062fa860704e533fe9fb86912b2933ee2fc924099f317cc80a4b738b6e16bc5b94cf5a60e195cad993ec99db18dc2444ce58462550a671c61126da4de266cc63d261533460eb8a3c999f195c8e24cc7964e132c5864ad78cb65b8c2db8ad69817302c0474cc5a046198a64fccc51ea20ec47a44247848e0262609d7392b22304a0e4d3b50392327a662c3b507763dd2156c65b055a132cb094cbfa5ea557265eceaf1d3a0eb47534c979942325a65dd0e3211611e2622c00704da31146958d3913a633e265cc445097932de2fd8f06996b3a5432e8ec299671954656c4bf097611342034ca9a60e195cad991c4994b41dc91f4ca1843a085410d8c9d1db1325e64e8c96993f15e43534c9d84164edc6214c97842e087c7674c958c76528a646c4cd0996249a4e4c9c91fed30f67b183b51f592f265e4808e987730f461d4c8b9a7e34f43534c879cda375c29a8f3085db0bb40544c859d2e3ca41dd8f20979316bc5e44667845208bc17c46658cce1774332484b8c26212a304cf211d2e0ed479745f78bee18242444c81a52a460a41cc839146a132c5184c7b852e31ea63fc6532c9931ee75683bd07723a8a5c2c123170917662ec8ba900f531ce2088fd498e308ac17d4c67825a532a4e6c24d13992e1608e8e448233047c70e40f981f204624f1c0df09d513563b384d493bf18a4b8146cb93c6277a2ffc6d70db217fc3938c668bff1b2c6e486db0db218242ff82d11b7a06f45c2850c98db116429e4c699906026462f4c679b5e33d42af8dc898c71c543934c618bea1814243432b86564eca171c28505c61a9a62dc2632b39313e02480471d11310e6218c4f043a083c7824c4f98863bfc1098f1e9887084410f821b1e0130f6109821f1d0d30ee74582111d4130e610f9660986f44ec4ca4c0b822a13342658b5297a7400ca8291f5005a54fa5e8cb5116d61c045af4bcd9fce37c42308fc8893337bc2308fc689272ff424c84931c152eee6e784971bc92eae10b821b1da12db604c84a08e87) (ReplayFast.packedGroup 6 0x181c139800707ba15cc6228cbb077a323a665c6a30ae615e4a5a8cb185f64faa45dc22f0d321a84351869f0d264a9c14088ba994719ec68a44158456105264cca191ac932466d182f683b301dc0ec85d2991f318400383dd0ae615d4a7182131ad62dcc5ba4c5d845e4aca624c9d31ad1093635182f72856318400383dd1a56324467e8c4929c609346a14c598d960e0c50049d3800e15cc6e28c5913a63422623cc610a79135669b8d53076635f20c6c6990d3e06440c68d0a890f001c01b8011194e1d146cf8c9904320eec6234213800e33f42bf8d6a8423084410f82131a2108466aa82111a4508660038d61189214d46654049800e0f7430285f5090e1f0435182f90c0e21440af8a1927fa332c66f8c911a8633f46b58d610432012426a43ad9962338466e83ad19bd310613480070ae635b46e58c5d13a634323c9cd6d19460b5c686424f8496093c62046eb800e0f7434c86a10d3e15cc2bc86930dd607223b5c123024e323a26ac4d52899105630385f504e2001c1ee85731e090126024827f13a9002620a8007006e003464d8cd51a0a03b4084876b0ece1e4c00482171a99002600487449ea731144e683bd19ad3d4611786792ab9356e4e98d0499af09a4003857319ad08ae00383dd0d321a8434f85730d2608ac17281c8939b001c2b98c4919fa27346b54d0382be15cc62283bd1ac931bea1e83bd1ab531ae006800118d60ef46374c4d801a313463a8cc390ee315204ec007006e313463a87451b3e315404e82e1198503360068cdb019a30fa292c52502be3182669c00707ba18142fa8d029933001ca0b8c9919a500060218007006e1cec3ad800125313d26877853c9b47001c1ee85f50af208ac92a4d958c0e17d49e594a098eb36540034a1987020df450c436386c633aa024c049008631d220ac007082a368a795c6990d3e013c13f83231a1536a6a0e8cea9a071bcc6a84c5198a236a468189d31ac1335e66b8cdf187e274c6784cab808e0114655490f8cb2243a793c06500be13aa78fc50b119d3c1e313936e81cf5c3c07388ab2d593c16882925f08f132be2fe85f51e0a19f2653ccaf19ba04846534caf823e049c6574f059bba1a025fecbfd15053c0636390729d5b125c75649f5873a2d122edc5d100e6176c455842b13e9238ea6f83de804b009400d8023047e238a37ad65f0de9053e23d814e9b2b103c6ca4ed39c562e3a639c41918e52e165b984cd1709374ea2388de8d6f1adc7804d218176348268ad28d24220d2a476cd1511da374a10cc21f04323b4a780c6b316753b267648ac49b1f49a483e828a85570aac6c74eff95da2b149c68a949dfb285c05a8a069b1f3a7c09281271c41283e50d8a0f0a8a2832181c30318c1301e6c78c069def142c76042ad855a496a778d3f10229038e21180e283df18dc0f74eef96be131c5cb4eed868a3d9a775c5591dd31cb48d4471d8ab61c72771c1d70c3a09625e4c55d17913b6e1d28f769db31ac41a282b5073e37fc8a14ed780c601841ad89ea998b33142b245098d4a0fec35f8469212614224f3d03713cd3b567df8fe29d9f02d45484ec9816a2a2a763c4cb148d3b0eaf6938110ea17848034eb9a3b24122759c4c72d1d3abe2a092529d5b104489f4ea7817e4472752c4c52b453a8e27f8e509b0f012c0288d869d3b3a74545833f158929ee35f86b51855128e361806687a30fec3fd8845094629ec1e84e9d868a3a72750cd9117d93a76562833b163138b65cc80b51605338e0e785b719c531fe35d839f2db6382444b4c19a68e198c04b84312dcd304e1208e2c8b2f0afc17c41af9826306207cc1b101f206ba07dc0fb2ab5045e3648116802f18ec2d7963d0b2e07d41fb8016822f31fc08b4d259a4a2f5a74cca9708722baa74ad5c91781081632982050b4d142628483d08adf15bc4344af595ea132458243938c2a0e4a202c3fb08093a468c186e10c4211e2425c5af10953a362628664896312c48004cf58c560a9c11d8cf504e13a2e9be86e29d131b0c15c88689d0f193415395389cfb0edc75d4df98de22244995414d8d421a640a64bc985a23e720a6c6a3029a028a261c5fd2912130a300c5f90c0219ea252c4a52d592e160478bc927cd1f361da8f6a823304645c28e20806700cc91987cc91db34540618df88e9700c43a587450ed6367cb1a9417059223b2630c00707ba318207fc07900ea03fa71bc6a31efa0bea037c07700de13a2538c67914e10b4e71b8f6105a63e2a2e7c9c91d8117362e785cd00f5399e2de83e31901396621192129163108cabb40ff916203fa725c5f90c0219fa722c6591c890fbe26c864b28de0fba722c07501ca0abc97e89929c7b0afc17b492d925a3a4c75883bf1e551bee37d87288bff11ec2ff8476910f039433b88868bf717ec301867e9b4b03b4a4f963498b7316c131802529a532f66d28ea5197a3a6242ec85d1e520ec47974d938cf21ca24f1c0ed293e3672318c92927164ac223fc47f1eee0ed47a5447f87620eec7a9423d8db6113c11e8d9283c318c40f0446f8856278a149c2b508dd000e131847e80030a4c000873b0ebe000c956407380e65bc26c7cd2f1b1d38ce2098fca9c5f0a1499b48318c7620c26b9c6211ae538b6102828e9c572e2c21c8afe9c3b1ac498b86d09bb72a9c2d68aa2919f233c6174d97877a)))) (q (q (ReplayFast.packedGroup 6 0xde1c893ea801b003c00086990d421a8c2fa869302ea057c051809d017a003433c847b0dee14f2006c00f0ae615e494b817501723224000815f013a02f435186930d421a64051808905f6001c1ee832f009243fc29d90692b3a30bc1d6807d04fa0844a01800d19de337c1bf8a0e801b001c01b800d0ed61cec3ad80ad18fa157c63b40498002003c0ba808902be02e435186930d421a64051853d185e01249fd40b98d461a4c35080010d32057c0518175001e033423d80b90a790336000800f02ea15cc2bc92970d460bec889813900e102f62b98579252e022435182fb017a32241a58d6b181e33c205ec5730af24a5c35182fb2229027635186930d42000434c815f0146003c2b98579252e05d4303800510a214f2044d243028a01c69fd8c2e801f181c2b985f5017a01c4007827300123d4a007c0711f0201c405e80010d321a8430386a30d26057c051800f04320022007c6070bea01c413785fd017a003c33f847b01be1a8c17d80010aea4fd42c7814e801f003c03886a305f6000439595b306a501c60448573017a34f468786eb00e205d40b0860500021a8438d800f0de61cb429e924508b212141b1830311a627546758c5505c23352044c00f0de6022403886a31a19022603881750c0a0004350871b0bea02f400786f30e5a001c1ee86990c0e1a7c2b98693048a0e4413881c920ee325c066853d248a116424283630606234c4ea8cc280e305d406681610bea17f405e8001001e1bcc396867f000e0f7434c86050c0e15cc2bb822b04e232ec393846d01120c8c9538d0f00f201c40d080ff098649142728da908b20272044c69900021a842fa85fd017a003c379872d0cfe05840ba869f1a16022406d86050e3614f4285845909be082a05ec0bd03b215e42b986070bea09cca5a818c83b302f400086990d42181c35185730af21a4c0af80a303b252d410cc0051e91076605e818d9f021a8c65840bd801e002c00086050d421c6c669400f800217f42fa800f017a063433e85cb0012340406f847b28b636ea0c6c6930d321a843518ddd191635b41dc8d58817b02f40ba8415279102f6000800f0c0a1a843518ddd1c362634116871b02ea00ce30385f504e217f434c87171b8e484492f8a0e801f17f42fa8681001e371c6d6855f19e500060008033017a039e33c840d000a14ec89140bd8a1636ea05cc5f50d2602f2019c03302d6059c0ab818c806700040ec80051efa1a8c07380b905ea15d42b985f50d261bdca0f800707ba0cbc019817102b641fc66b94531cde08446558011000e00dc65387451b3e08641bf8486806700040ec800501ce02e42ba85730bea1a4c37b941f0a76001c1ee832f075a09f4009821102be41a4a01850b06c6353464d8d6519aa31e41dd80330192339a05cc0010af215dc134817102b602e2134c0e70d26076400080051efa1a8c11792af0a7638dcb4582690027004c0bb426982be41a41d281a883b314940738001063e076463183ac8427001c1ee86a30ae60bd41348a190426538c6c68d428b97372c00383dd0d4615cc2ba910505f61e4ca1345258002039c292817102b622da292c5730af2172c94b852502ed172e18f81d90e5a181c35182fb1b16430464c41d98bfa15cc2fa85750cf635b46e58381035d039e00085fd0bea039c00286f303b236eca3f867b1a91039e00080e702e63dfc18f86a305f2172c1cc82a70e59172e35182f90bfa17d465140e782c205d400081731e56039c1c888bb063e3444270c22f0bfa181c2fa867b2a890c7e2b98575248653b2073cf2b0d321a8c34f83532d1652e468540bd800a3d4437b405581ca10a44614001800201540b8817302ce02f47c0800509c102f6000817300aa17d434986f702ce05c429c85730aea17440058f071f0215e42bb93eb01ce042c2ae80bd005d039e2ba85730ba217f430281310466039c2ae40558002059c28580551f02000402a8171063e181c2fa827309c315cca028f52863f181c2fa817104e61a8c2b98579296a0c7c6ee82f519310c7e2fa85730aea17442fe868118c60c7c6708cdb075e337a0f8c233256501560b9800080131a8c2b98579192207c2000c50b188613847c0800909c2092c2e580550d4600146d182fb0a7615cc1a993f727ea13ac27294c1091e00040af8f52800331d46d486070002443a18fd43d18de34b2000c2ff063e0c740088d0f000231ac63245cb89c200240028dbb049614ec2fa85fd0cfe368c3038c8f27be41a4148424b800a332a004c4e11f02002427086070bea092c0af82731b46340c66b424b801213846dd81770bfa17d4393872d0cfe11ec2ac853c801336a46dd84e10d46002c29285cb05ee4f6c6448ceb00123594682824b1a65172e6dd84e10ae615d4a3386070e4e332c98290ef0b9614f2621c15702d60632270cdbb1a2a333402a8c7502ea05b40668da902c21bcc00380370ae6318c3968d090a7a116426f84e10416348c69e8c4313aa1d146cf8e931895082e0668da9000e0f7430385730bea08ac6ca8271197602741058d0f00f60d3c8b34d238c0e1a8c2fa82711a19333637985fd0bea19fc3964c4b989651cc6664d159b761bcc0058d119a12334a686c2f9073134262ac872699fb1a8c17c8d14916f15e42bb80b98262444c085802f017222da66ed4051f01323e2fa85fd0cfe) (q (ReplayFast.packedGroup 6 0x2d44a18734894b0dc415889b9022911b617082c9073e16a423684a5249a1aec6178549244a1c1c44c889d08ee20dc39f8b7716b624e449a84b50ac112962d4828505921aec2528627185e152491287071132225c44e8477101211a441b90270e7e14142838561096e16248a283dd147a13ec8ba8b5c896f1aec5bb8b5b126a12d6b968936894b0b2435d8b5f1476153c3838899112e2024234902722ea0c345b5446d85c20e7c530853908e616642f985f90c4e11b4243c53f10fd11b651d86bb16ea1c1c44c8897204e48ac09d85310d36045462b8b9116f90b0682a8e00807300e4170839f0582121c35d909d113e1d0444b9027113621248bf8a351262085a160c6bb073e427444f8741112e409c44c8469113621248bf82e1072a1bfc2838217092a0b0435d8549213a2264234850107ee225c40d846c892b0e544c040398d760e7c84e8899106e226c42482e10072121caf68a3c88db28cc27386e5146211b452344878d7642741ca8a610583225c40d82c116b2153cb968519032a2d2a160c23b112e206c44d88490c7a196c16486d7148e11dc16086e50bc210c4998952716cd0b0611d82c116b61964adb4477913211a42a486bb0a0a202444b856b10ce0ae46f642e1873e0b8c23b8aa5090e2a9a10bc63d0c2e0dfc11b805b053a48ac3b683c10cc60f1410b8419024e0b82243c6bb213a226441b8439150e57b42d485af25da2a8a23bc2e3153e0b8c1cf8549154e4a0444c846908722a1c31386bb082a14149048ddb15421aa4238cb5d09ed11b621884c51471118e25a856288a715144f344158d624dd4940440d8c8e1714b7c40a38d66028a1f7c38123221462186c54106190b0677784cd09962d220efc2c103bd0eb635d8e770a9e22521b1d62d080d0d2e32584be866f39f47d643358c9632b2197c3fb000d0c8e58d80b517d50c7e1429522863718942e6867a8633188430f8a3283bf077c17a43178a9a42ea181c11717a50b8e1cf846685bf464c0614293950e02d455342739cb246b2134d33508d5097652b926f158900967c38ea31f2100060008024849f0004722423d800208f2126c0010bfd092e00082e2845700046ea422780020972112c0011b3108660008e2e842700046ab4211800233fa105c001096d0766000850e8393000418d4091800202420c7c0012621063600095fa82a30004830414d8002588a0a4c001297903f600080fc828b000416f40ff80020c5a07ac0010ce1039e000876281bf000434840db800211da06cc0010669035600080f4819b000483d40c380021832016c0010d4d009e013802d08a621b205ed343022902e625a8ebe815b50b440240a38ada16bc9aa409d889e3484436408b86fa3b62044c385052501f625284ba80f30fbc34140098db60022038c0e514e101ae0618f1a80b70dfc3a740558d621ada024c653182500de18c8224806711c445840138d121252008d3b911c1003e30a8a5e8017136c06c40098a6e0522003c54d14dd0016310806a8003142c6d9800100c2019428a800100b6018c2bc8573001200140f6806100be01946dd86f30a760bb46db80070ae635946ad8c548013000403080650a2a00046dd800918c62742004c051009a4f3c0a840018ae617d42ba869300020024005817102e6059c00780050dee3df4a0f8cd701ce001462480070ae630bc2af8c50801f0024005800f01160352007c00902e20042005c00902ce002400581710025003603c96f48017003400480010bea1a4c64e81730dee002c038400d8012059c0078009001a004e0b98cdd0c0e17d413985731ea5003e00680110016003a008c6a30d261a8400086990012056c0518c46801f003430385f5001205cc13985790ae652d42ba85d10bfa1a8c657868105ea022c64c400d82e2002600086990bfa15cc2fa85750d260034004800f000a3df40b5853902da055c37b8e370066507c644818f0e3e1b2c624400f8012003401b801302da055c01987c100221034007403381c23cac982818f08c622fa009c0370012003400086990d421a8c349814518c2055c051853c8013003400086a30ae615d40098033000a05ac0248009188a0bec4e6824f13a611e429d853900aa322450b8a1315a2282202ac0050bfa0d4cad88a0080930034009803302d617d434986f7000a000434c86a30ae615d42bc85d1296a092c00590ff05f609340c7814d18b21352019c0130c0e1a8c2b985f5006e09cc0198009188a0bec50c89cc8067004c30385f5006e09cc00686a30ae615e4a5a82fb0066002c9c88a19049900ce00986a30c0e17d401b82730af215cca5a82fb0aea174400680010d321a843498caf02ae028c019403782d60032009c16d0019003e6308212801b0034007801280231f04620400f8002003c044800707ba1a642fe86050d421a8c2b98f7f006e0be438d80110de61c5c6e38227220a48445658545157d00460078f7f0d4600dc17c8011073100de008800f0002003404486990d46058445d8f2b006e0e541a9968b066d00de34c85fd0e3e1c9c27080551b7500460078f7f001a004401b80e7278e33f201bc0050c0a0004350871b000e0f742fa8d5080230014122800f1efe003400086990c0a1a84351869f0aea1a4c01b871b02c20e447958d8b2d164fd467b8da9002232ac29e919b08b2234c43b8c4d187d) (ReplayFast.packedGroup 6 0x1fec7018edf22ea08d450b822522c62adc362885f15c104be1ff853902721c84576808f073e051c21a86bb0a922adc38386451136225c805902702b22a9c098812f0df90566478814711b104e6047872b0272543c55341398a72051c2ac84352dda2ada099c63d0c2e0a7411b913906fe016c42b8c18826322143f591a115d61aa4b778ada825f0dec1cb967526a2285a078c21b043e198206bc63d073e085c85a40cba79e385203fc2f71c7a1a748fe81ca808f011c8df40438aaa05da01bcf3d03023a5c0788e4f023e00dc6fe807f00863cdc2af8f43033a069c7368f2f01de032c3b8839d0225032e3be8d9f01e2393c01b8dfd00fe060474b80431e6e157c7a1819d1cda03bc0658dd7010224fc29a91bb0281032e0c08e97006e37f403f80431e6e157c7a181a71e8205d442e4043830200dc6fe852511e604cc09c833d01e2393c01b8dfd03023a5c0cd81a71cda3d0c7a080cb0952116423d8dd70806010c3aa40cb81e215d4727407f81e2393c01b8dfd0a4a035c79b88f3026604e47148f2100fe0c146498f2f06120a1a03fc0f11c9e38a40758f2103023a5c3b8876f0ece1e046648f29025e032c03f8dd6825f03c4727818129ee3a5a06bc0f11c9e060474b80371bfa035c0cd8f2f076a3c8409c812f1e8613fc9d58f3281af04bc7a180f11c9e035c71481811d2e034c73693a51b9a13fc799841f23a60cec790412f81e2393c06b8e2903023a5c06980371bfa14940ce81a71cda3cbc9d283b51b9a0b2479082ff2311035e0c08e9701a603c4727811f006e37f406b8f43033a069c25681bb0f06367c2738c8681af00dc6fe81811d2e035c736819b02b1035e09981811d2e03c4727811f01ae375c3a98461095a3cc206bc0f11c9e00dc6fe852501ae15da078cf3d006e37f40c08e9703463d0c292812f11e63cdc2af8c2e80ff05d47a04037806e39b40fd81811d2e00dc7368131032e393c08f819f1e863cf47a0815f1bae01fc3ac8f370852474c078415982b22172098c0371cda060474b81fb10b9031608f80c505fe0ea424490550ee2123c2c040f1830231ea021c1811d2e38a409187690ee658d424482c906760bfc79e8f2102724b9c28640378276060474b80ab1a7617543af87690ee604c40fa80f11c9e06a408f848907361b0c01b8e29136a58d201bc0371e42060474b85d50eba367c09883bb1e520bbc5d58ed101e2393c3af877309120c04361813b015606a41cd81ab0a7e047c06280430676062a177c2f1038a091413594191bad062e3c880350cde1d241b887c71e7a11a42568501081e3cc201bc1811d2e17543af877301e2393c24482ff0262149401b835105d60b9c18f40f1826234fc17e831103163c8401b8f3d01e20bbca32832b00590c4617e813103020cf40788c6685fb04c40c08e970baa1d7c3b48e29024658d416482fd261a0cf217ec1811d2e38a40d28f4309f63cdca308f3c8263060474b85d50eba1df43af8769010a02ac2928f0305160eac1d281311c52048c07696350312050416483111c9e069417e8f431e421514ab1431183023a5c71481230ebe1da4b1a837d0ee634ec64983110ae648f2098c0ab05160e94292818b1e4204c41ac418b83023a5c1dd818b1e510d46098852506a115ce3af876903023a5c69d8e29024658d4a26837d2e2e0e74ad74489823e4ad20c0c5731e8606440c9828b009e14944738f3d0ae63d0c0c981910a4a12240c38e6d1bfa02140c08e4f01de10a420f8f371e6634a4a2f855d0eba145c64245818efa157428b89288af3013c14545778e4615d627f8f328ae73cf40c08e4f0a4a13fc7998051083e239a292d2451e79062e0b98f408303062c79781811cda14941b08f288a4b05b47a0450f873e3a8227dc1231a89139e0b7885c850f0a1c78144e18abe3d7a26dd10d153113561cf80390d7615245c584c38e0e0e0484a44bf92aa26942c089d6885713fc730441da60610ac20e95e487f30fe42d992a2896f12dc358839f097e0d141be82b51bfe2fc43d787d114b257dc1e08637014e08ecb3544bf8d6202d41cf8a8b158e5d1c72686410d9e593c56044b7873e18cc29d84b7277e029c1cb96bf157e12fc8e58ac2897f49dc99784c5261112deb5f8a0c896b18848d994ff04a512969be9008842f117410b42f982e60be206ecf292a8603747028d711bbd121e31d884a88db28fcb418a1c8027196c61780130a722d84243854100722e34285846c890f302c7c48b5288db4eec57e855b073a0eac7d84013985e196c29c8039002614fc2a08b650213046c8d44013985e196c29c8039016a004c5b289a715e5004e35a8013102211a43f2881b100e20ac439851b0a3213d427985630ac24044b24858d088203b408484d10fbd004e170882910ea004a170c6b51036201c28c830d056a17ac43340138ac213442b181b70d6a14148d190110da60f9c1868b5d100a3ff487685eb0882146c3c480ef002507de395904080730b841ca839f0d7600e423681f714c214e423985990bf2183c31384a5090e1c1a252ca3b046e0dfc5ba8899112e409c25241f788da0e7c35d8c2f0a921c1c44c889d106e1cfc2b181b9036e07dcaf68b6083ef152435d8707113a1cfc2b0889710362264234851b2e5a141437285070a0204fc09e84410822134c40087db0ee60ff408987d703ee))) (q (ReplayFast.packedGroup 6 0xa1c0cb800d80ea156c3f791a90d8a1c84006912302bd01d6007839d0ab60a1c10493bb0caa1fbc1d591a9017e1abc3628075036a1d942368077067e4a945408217078901de1ce82b9078e1f543e987bf204e0c54189811103ea06cc14a813b241d01d605f80f900ee01d419a86792389086e1e08217a1ce433a104c209001e086c10b821b0756082414b855b28b21abc34d800f057245d41ce87c70f961efc410823d067e093a11ecb8b011e46ac11e424f817e5484145421bad06003a10bc0b5150108261048721095d082614b800d8ab60eac05f8ca9001a45ba0afc0bf0756156c8b79565196500ae015815d12fd028eaf8809c80e30e7499d400f80e2196c143855b0fde1b1434783ab277619540078017817e49a411d8635072e48b41518295209e082413a802902be25fa007c55b00e2196c1438301185e142c3f786c50d5e1a3c05f83ab2776195436c801716322cdc515829d0a8218ec0078afd108e18cc5f295f109ae22249cf82fc802f0c0400b8a21144e5b1c50e80a32be2281a00bc3010cb602fc30b8017162a0a74b63854115f23cec42384452be2093cabd8eed152101c62ad91a900e24eec10b8b270e422c8a10bc55b235202fc9dd821704e21c8408a8305162e086caf88afa860b5c743f742718ab61fbc34d80bf00e24eec1438b4321e62bfc138821b8a8246ac40e90ed08d2209cb1d92bc842f1fbc36280712776085c5a18b39152e15b410d42178fde1b14357855b23524eec3908115166a2a4c808856d042d0c0629c8dc885fb2cdc54a8a2b2ad62cba038c6dd050e4eec3f790f30d3601c41c0831080e3079c36e82870756156c8d487ef0d8a1a6c8798305277619541c080bf223a0a14180888b110a223c234883721da1cfcaf6971b05fa16a488e8301111a45fc5108b15063208dc2d68b1329361624b4b904f00e20a2a182c6dd050e4eec3f783ab017e43cc34d86af223a0e04182831195fa023cb8d898516310c16180888b106e0c148078a8c860b222c41b9011150e5c6c4c28a8a860346cc8678a1c85fb150495e86e50ac20fdc21884c526510b0e3718331111500b614282c300590be602580511af62f9479342f1846e0e1c6fc837085df19541d587d8850f156c7744017802e424c42d80bf050e564c11a90d2850f15b431d85af002e2104849835510b610c48444271ae362c6a11ed71b17d5089617c82f48437404435a821790ea0ad443341cb80a2009c205412face204bc775837d07020dec50c812f11ea085c5548271292608941cf863d098a1524b8f889b10925a841de928e825f0e041be88f514320dec097886f028e072c10d854715de19242ac95b106a655342858f6682a319240a840018c561b6c000823c84f7113c0a3855710d909c61be8ae6825f0df409742258702524c50c922f2c3e21bc10dc37d2e4e2aa20e5c537089218dc053922f0336072c4384217833607ee2ab945683df151c8f941e18c3e19142a591a1111a42a43fd89dd013246320e5c66b19f104be097838111e904be50c86db0c5600040a38557047902760f08ac50396023c04e8aeb025e078456285e7087a10dc55b8aa70a76432c8f1868f15b61c6457684770a4d0786047809d15d604bc1ff8539028e478c37a843515b6112455b9737154d072e047809d15d604bc1ff81e1142e539c1cb853b20821bdc5538adb0d1e054c55b87190395078604781ef03f62bb42a2888303c107ee09791a883df04bc29f8519103a208c41084690de20784576855b156e0c845708813075245d454a41e1811e07761cf88a2831710dc8f6409d83162b14047812f03ba2a9c1c090cf111e1cfc0f7888b1012051c36e88f10a1644d427997211f2a2b6c1ee8ab7073205d4aaf81e10aae02720f7c147086a5c8455b41dd8a6e3aaa0cdd22f1622108c05392f527821e140f7418b87024e1c57686dd031604549958885075643b438e90b28317062c097938715da0e04af0808f152a15041ce82b91dbe40bc2f790f683170e040c041398f92226c89b412f811e04e4575812f158a062c553819b022a1c840e5caed03770e7c490419b825e2b140c58aa7086e04e4575865b0c2a133439581bb103e2084854819b2c7e025c0e5863b0c7e2b84b658ab683972b6c42483ff257e198c32f878b142e0a5c2d485ab046a2b8465282708377062c553812f23562b120cdc4cd0c2a04bc562843707fe42a4424963f08ca025c1ee91ad0b52268414b829d142e0e5c935418b82722bac0c5853b025e2b141bf8a1703362bb4395839f233e228c4328ab68337062c09c8aeb025e2b1439081150336468c55b419b86f6065e828921a831704bc562854102722bac29d86d7025e2b140c58a17032e1c8408a8617053a066c55b863f0996198c42c881b2091066e50b8115053a0ffc2ad93bb0caa111479f8a95018609ec1ce8fb6832f04e4575818b142e08dc29d812f158a23ac4778aed0e5642441cf891d1136225c8b0917f204e48ac1b8813d027e0aec28c90490bc210c42208ab70e724d1432584d90f2a025c12c8257042a0a5c3c681dc831704e4575853b072e45f209cc38102710606378815991221b8a09cc6dd0e5a0564047812f158a26142a08aa721e604e20acc6dd0e4d04e655b8131887a0fba097c08f025e2bac393872d2a1e15645538acd07022a54867888d110a) (q (ReplayFast.packedGroup 6 0x3c3424b8f10828700f403e83ab0096031c4bd8051092615740308065137a144c7f98537028501f601e80c700a2012c6bd96ad089e01f42ad8bcb12aa457c4d2407d80960144b56844f00fa35ec2e185a91796018c03281b3024212fc5d485d68367156c502403d818e06cc01e41ed933a1b944db41b387362f2c025805100fa16a4b56844f036607b2109c94721f2446c38386af12ed07b620a89f7132a457c4a341b380960144b56844f00fa2f2c2e186ff00c2018c03290c30242175c0af86bb06ae0a8c2888c2f05da3dac19d8efe807b031c01e86272186065c4b596bf11ad065e063806500c2012c065805101fe125c28a8fd68243430c00f80212082478c35483970a7655e207fc06100ca14447f1403d818e012c065839b009e0134031806501fe43ac44d8899112e211441b8213007a065c09089cf0366125c72e8f110612247c0af85d7062627920d9c051009e01346898853123e057c4f241218d621cf48b080c7073604848ee873d00a2013cac489c323060dec5b481b282432114063804b019601440278041009a018c032859107f246c42eb8d8902420c4c4508311062a3f3c064849118721d1c3af8795049207b47484249818e012c0658051009e3c34341801f048a34d448c929722ba37920f6c051009e007c0318d7303da11e4b05824912310c5624b85951e210c4618892a2862716b44298311892e3fb20cbc31313ed00f61cd90eb113220dc322804b019601840288063032e00f44fb831113c2057c1ac43119396186435c9366807b0e6c35883111c3a16a43418297070200f2188c051009e273c36891cf0b5256244f24213873643ac44d88450622031c9ac89e50c4a1a2c1094311818e4d641cd90eb112e1cf418889e1062a0ce419f9009068a245445c967711c90c5631286451c3a16a44894313873643ac44b873d018e3a1c80488c08623031c31282130b5221aa182d44925c21ef2109c051009e1a0c69386010425065e7b184971eb903fe1cd896b12e64a0444b873d20123a1c45640c781fe1b7439381970ab2031a138d6831215031e5d48271018e27844ca896b06031afc19740c7832e03fc13887150db21c3c0638ba913d65a0c35a8905122a0cbc48440c780c2018c1ac835b018e0862138c55b032d06ce1c388b8828725ec8f9895481ff065c0a180ff0e4e2ea44f286b30ab226742ad832f12e503fe0cb8051009609c4313872101fe06cc76b84730a72157417ec08d2d5906ce390806100ca1454617862700a2013c00f80210096018c1ac828b223a023411e86752d5a15740a385390a6211cc34a81eb0366524465b8f650072126c6c242ed816a0a8e4918909084a240211ec04f0096193414a40ff832e09c43908627003a0084032823d05da57c423983ed0a7213c42ae80ff00a2013c00f804b00c6243c15389da81ff012c02896ad0862189c23985390dae14fc07f82a302063ff44d29395121103fe14280ff058d0bb61388197047a0074030810f0547017c027801b009619340c9819f02f605dc29d96cd015108f61cd87210c4e14fc030805f009e007400f8021009a018c03283950de61bb41cb810f03d60d6c0c9819f02f20bb45e5855d0892352c24186a50d36524419985a9047909c60cb872b0ab2046a11ec415036702d44914143828608f40cb872b00a2012c389808f022a06cc26584cd12d632e44a341b3822a023c5d489e10a7e15642ad899512d615a435f843d128e101429d86330b5606cc4e5423d8286065c4f689b70e522ea438989e50ab2267411e82870e6225ca11ec0510096132c2668973197225320a1c9f7032e14fc028804f0e4227f40a189e102be56242e2891b13961af43fb8899101244d401c80670145050e39089fd032e14fc35c911b113211a411e814312d508f639089fd0c821ae4047805100962f2cb568947089e5c544ca41b388e6007c03186a90365085e01c894c83674efc46f41978096014425d81b312ba065c4b9821700c201340328271047a2564a8781470a1a249c7ef8e131cf6397c2678630847b08f409d93d91046208487686f1111e209c1519561036a158a151c39b203d09c64b9854112b2051c9cb83a904135a0c48241b3842e06cc1048983028e08f61d59396836715340d94217832e085c11e424f8c5e5a9211ec04b00a212ec4ae804b00a212ec4b9897b009601349c387cf12b206d437c41978096013c0cb823d0e4226f44fe824f0cea0a2c05a83a51245093e0258051097625ec2a38627009e007c031958913d2093c2d689d70d52162c1388fcd098e55044aa4271809e012c2ca8dfb092e3c3a127c05100963f6470c84971fd108f602580510976018402f804d00c6019410b897b12ba259c5d485d912c625ac2d7823d279e10ac7ea423d8096014425d896b12ce2ea44b185af00c2017c03180650bb2013c5fa8c8d2be2235c1ad83451ee1085e61782098a8e06ce030806500a2012c28a94a6832f1bfc02580510976065c395895d00c2014402780650a2a25ac35885491e263f4c9ca890502be258c88d859526e9065e617805100c2019428a804b0a96529a0afc051009e191ca6c40f98c7e5a9a03bc00d07563a9a03ac6d9031e0032015c5c5247d003600690f3050e01d425786f3001a18cc2ad844527761fbc1d580bf108e401436284d711120d8c015848a80eb) (ReplayFast.packedGroup 6 0x3c9a012c9f70872247a010c147027600740128983073e0082012c0250a7e007402087f72236051c09d86ff00361314028804f0aba12ac2b08829103601642f3851f1316536448440598e061ac461b4041804a14fc00d84c5176500960128157007a0614028804d1f6e395427f8fa4807b0e7c00e4025aac20e6c0a3813b003a0184028804d00ca00f40b08515185e24944ca86b10a9202e4012403daac20e6c01e86f1113e007400d89ad130643444c5854922b63fec020898e807b55841cd803d003a013c1b9922b11b622bc23e8391133a0e0469c803f1e12261c1828902807b0074010c6bb243d007601e801d003600844f4872b0083014402786732b11008601e89fd003a006c027804b0e4e1cac33c86690ce6565c00f802100c60194464804113ae42648d681eb2be20fb2020c6b30b5a469c99389552be223f201ec01d0082006c02f806509d20be432a87150079010600d86790756012c2bc403d809e012c031828b052a08ecaae403b8c36062a00ec01d00be006c03284af09ca06cc29b814f1752018461785150076017c00d806509ca116402580cb098a3e24a798dee807701444c5842d12b100760d9801d134a00ec502801b098a00f402089e900b227cc309878713f9016600e803b003626944de84c50a7a13647c4897a8083014402780410b8a5622020c9bd003613144f994e1111e150488b403d937a00744d2803b140a006c262806100a2013c025806313ae186490e888d110a21248768c6d12aa1c044bd8bcb13e647a44f486510bb6168a01dc01d134a006c262803b0a76255479384370c4e04848f789d68077007c03194e70be2478c46481eb11fa275c0eb8efa803b007450285390365007600d801d007613644aa803d0a7e26f426291f1234100ee00d805f00ca00ea01ec01d089e006c02f80651b0e00ee0e084ea803b006c02f80650382139200dc0c7007a010400e801b137a00ec4bd84cb01fd00ee02080c7007a007400d80eb0476091402580cb00a2170c6bd8697031a14fc4d58955134a185404c908680370144025819700361a5c01d805912b24e144ae40598036031c01e8041003a065c01d8059014e012c22c811d01950166309805f00c60abc0648037053a42f4457403b8096014400d8697032e031c01e8041003a00ec05380c90aba124a01dc04b00a2006c34b8459018e032c03281fd0285006e0cb80c7007a010400e801b02fe082401d8059011a085a01dc0510096170c6bd94c7010e14fc218839b22b6226c44b88491036085c30a82970c7a01440278663007616a4a6b81ed02422e12104c01b018e00f4020801d0c26082402c8d7b0cb2021c29f839b24f2084a02cc059124d08260cb80c7007a010400e8c31011a24aa0bfc01b032e031c01e8041003a013c025828b20b60e6c104861321aa05fa104c0c7003608ec027804b2b2e17cc1048051121e253404689728413007c0318397115209ba0fec53b088d065e0638197038314dc0d9d3cf1fe5065e063803d008200740cb81b3091e24cc6468fe70a72015c4a641b380a2012c0d986ab124d06ce91780c8832f031c01e8041003a014402584590036023435580598c2a18f4030805f00a2013c031806512ba13347888fcf032e0a5c331885720164e3c48280592006446c4b141978c7a013c025905b0516258c1cd90d10b2a428a046c0c7007a010400e804b00a2124c29f8197011a43ea0cbc85720164402046c0c7007a0104028804b092614fc00e84c903660a8c22c801b048a1854065804f052e0a7c145839b0326456c75a889b0132047c1de8849011a3e34aec826b015316c4779401b818e00f4020801d0096032c02f8051009e006c03182af015200dc14e890f115a0264046417f80a2012c49e898b22be42fc29f84bb12c5050e4b9811d9ae20232075c05f00c60abc464829d006d032602f80510096018c1578037053a1a5c456408d80a2012c5dd8de8803b02344f689f300a2012c00e85c31af6155c090853f131e271c9e78ff323ae14ec01c401d811a27b4028801d0036007c010804b12ca124c2ae801f00c614e4a7385f123c64f3c45e88e903d605fc4e3408d93e6007400d801f004226c40468965270a263c8568897113a1cf439f9721128248bc80488bc811b35ec4d889f30d76155c80c898e810f0144025808d298d010601e80c7019201048d480870a16064c7da40878a16021c075804b009a0eac0d440eb8b9e067c7da40c9818e00f402080510096032c1d58248810f25742ad8d7a80830e6c36c805f009e012c031828b011a1ab432b81fd018500f60638051009600f40cb8041010e0bf48b486c7011a5ab41044087818e00f402ec06100ca144c7da4041832e00f432d80c700c201440278041003a0084025804d00ca032c17686272186050c090810f230a0fc471283091cae3eb47858fa71c623b9c7d080c9082203ac08e81c1041a0f3402e87451d5a1ccc3f4845b07ca117c04383fd0b92275a184c2ed02860bf6028804b011a5ab41cf897a85db012c02882fd12e50a8e02580cb00a20134b978e5a84933eb424b8fa68287189c090806300ca2ea42eb8948807b031c01e806100a2013403285151cc613fc7eb407d8a92257201ec0c700c6019401e807d028609245d4819712e6189c4a481210bad09260cb897a8367012c0658051009e))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc02a91a30382062c32d8397002e2a6c0ee88190d66338a0eec23b15362acc053881925961b1410290772b9a07720e0cc2f2d8e015200bc3ab0cae1fbc9dd962d0ab61a3c00b410f985e062c02a8397013a07040878c1f06fa195c93284310a1615043728f911f1e43b42ad853b0026209cb908bac821f043c2d48c2f00aa29cc9df8143235a195c1ee92650862004c30a84cd03d61192087c1c1185e01540f6810f14e6004c9df410f813a08ec02a865b072e1b5c5bb837d0a76029caea818f25963db47cc8bad00520ce4af493c30996043c16941ed985e07b4b61885883db30bc02a8615099a10dc1cb863513420a5c935809708d607aeb5e87ea83830274617818b00aa0e5c31a86d70c2207040f581cf1332015430886d70c6a0e5c0c58c2f038202740f581cf0b06200c42d95a7106643b40f695d5171a0bbc5a941ed80aa0a5c33085e70dc907ae11d8055072e18d4428827504de025c14b81eb06fa142c0098f8e83d710dc2668269134107062d485ab03d6073c0e084cd007507ae2d585a90c2215ec32d8999038241dc0ee8b732baa063c14b8bb503c71c04a1280f883bb4bb491f83532ac6142c3958f6a8383027411d885104de2e345bf86570d8a4bb42d0835315fa09f4ae741ab909242a430a846b0356198a0d9c883114506ae04b829724d5062e0c5819b85c602720c6c3531d3a3d1a0c5c18b0a72015437f865b1649062e02a86ff0286062cb5f8055031a1bfc0a18439151e210c2d492ed15ad06362db8842831709140c5839f2d7e0a2425b8a9c83175afc55f414380aa196c1cb81f680ab015461740ad9c1a01ac6f3407b84660c9a020c0411d3d0156056818b033606ac03d80550286136caf88ea1182a0634ae3973a831b2d1460f856b057227620a1c07b03160b24ab1835300aa0e5c7508143183e06345c6853b06fa3d320c6c3970691050e0c580b51666050cae38b008287062c0c6814280ab01ec0c583970c6a1b5c35481b308ea015426d41b38d52191c4b49265054e00ccae14055859228440d980b500aa2cec2b694b683672d1461586c106fa15b4153923d04764c4a03dc19500f5054e3f282e080f7054c0c583970a160b442ae8f911fee01ecaf8814306fa2b2203dc07b06fa2b2455d96c9155501ee15f807b03662e745ab95c7176106ce0d98b6516f61c0478e881d24122e0a0d9d7372d922f6a0a1c3972be214ec05381b302862aea0d9cf892ad235da0a9c18b032a2fb45e18701103a11a42a1850b0aba0c847f78c2b0a761b245c694af02a6307a0d5c1ab015a0e5c1cf850b0a9248947c882a71b2d06ae056819b03161b5c29f855d031a00e41cf892103561aec38388971c123b2423b84751a4906ae0c581950ab9066e056818b072e24ec29c81470d2a3c7c2968191032644720cbc5392901065611d82a7074a02fc887418d8a76467a0c5c397075654720c2cec11b4e3e52056c397015a0454285817f24de49ec8a68f950d1e1c642718fe306fa0ab20bfc11b029f24ec29c81470ab21a5429640ad815a05fc592853b029e0614818818a830b0614056817f164a14ec41091d703ba2e220c2c0ad072e06120c5c519032a2f420c2c1150e5649bc8208ad914c6306a056c14f072e02b40fb8bd4815b053c5f4839f164a14ec5af817f0d7602b489a417f829e057e572854117d1053e29c8b2481b314ac06c414386fa2fea099c72b229904861cb95f1014e29cc11d82032595035606a810e823b14ec09940ff8c7a5882075c387046e12d2031c23b00c501de03b8286805b1c8442a401b803600b2000c01b0001038600d827a81b3006c0cd40cb80360c6a013c01b004d032600d85cc818f006c152401180360042062c01b1a31024e00d80928173006c473408d8036078a043c01b2a6101f600d88d880f7006c3bc406580362352031c01b11a1018600d88ca80bf006c463400980360022028c01b01c1013e00d88b4805f006c017404d803601ea025c24d01b236fa020c4e11ecd00f62e38fb0804b06dc2b140218c2247a200fc545003b35d42b0401b985e007400d8025003e14ec29c8021074610e426a89211329008648589010376242200fc01b004a007c02088cd003a5afc48d401f803a0094010803d0dfe10e4025801f1181012e00e8051009645d41bf94dd010e1bc431c8645052e227c8a587f70c1614fc802807c8037006c0278025003a017c4d7839f009a0104af88539127a24844c5405f803a006c26286410d7230bc2a4805997661c0a027c05f00a2013c03294d902be1944274404d80c601841ad804f009a0cb2012c059074a009202ec0c51cc5016601e801d0dfe1c9c02e4025804a016400d805f009e012c032839b052a08f4046405980b2193400d805f00ca023632c84e880b30094010801d0dfe006c02f8051009e018c8a582971b26016415786772b1202e4046891e8173021c01f88c4810f1af4025804d22ea1d9437881b5113e476c0d540598096032c00d805f00ca0914153809909d613a40538c5f031d009611d801d004a007402c8087011b229c0a58914810f00fc00e40598c060074028804f0b4e168c35785a904e2016404384391181021e00e83a11b9e225c81d4059914e129448d40418082006a00fc01b003e018c91694e7072e18d4a2086fb0cf219a49759264808317c4af884730cda) (ReplayFast.packedGroup 6 0xec2ae40ad802e30cc01180a7048a303439480ad00762f12056c43d0e0218fc2658543103e37cc3fd8b6c80770914247803a80d757f4167403b831e02fc62f806b190500d61ce833b2cd9008e01a8805018a008c2bf84f2806b02b406280c70046043421b90ed0afe07442be8035056a09142b590312b161e2409e813f021e13f41e7803b09e6202c40490a911164a140a180cf282e280cb37410f802e031a086c0170afe15f45c783852d461b82011c0ad056a031c062856b021e178c08d80230f12005c5c783850dc2222c3d9810c8047043c2f183e50045043e05682b50ad6046c08787888237031c05688332512046a0a1c385219d046e08d8017171d046e1c286e6821f02b415a80c7018a380c4cc8017171e0e1430c83710dc2043c44583070f664ba2087cb01002e2e3c30c85a925da2e0c2d59071171206545ab410b843e0ad43a2873b0e661e5c06cc10b0e99031e06280ad0ad6031c4a9894f148218740eb82b5070608dc06c810f231e1a1412c821d01fa027c04d81070eaa0b743f3879b0f6a1ebc09e91611c061e242c2933307c21cd43a6830f0215043e1c182b503ae1e8c3d9896f021b0b643668b8c81fb08dc1c182b503ae18743a4873b0eaa1e5c073810501fa09643d1879f10061ecc4b78e0305b20ddc999813f060e042c2c281c307c21cba085c59303fd03f604f809a81cf08dc1c182b503ae18743f38907027e026a06cc5bd1719027e1c180810886027a063c0ad018e299c28b89f923ad031e0eb8998818b469c0628611015a031c419888524ea290400b86df171d031e8d380ad0ad62e3415a880e818b469c0628b71129e254c05680c7171e186485d921d2dfa285489990a1111607541f188291012158427a80d3020e44fa063c94f12a6005c520861d03ae49d40118833107620f41f183e121da1cfc40687a90e02146427a85ef0886041c08285630ac2034c269913f10021ffc39a8d9f056e1d34a3b820f04a903162a08b708173487457740ad9556145c36591d6813f08dc15a83770f96208428e4091802e295a031c50b1fbd004e009800c80ab131c42f90e50ac10146321960b046a0f42027c549272a1ad49068463058500a62a086b529ea472419f83bb0585008eb0e84f2802f004c31a801721862fcc02a40138c6a005c239839700521a7400981e5265a0bec0b889508027005c31a8397004600a436380b926b611cc61780552be2004c266850b21861c34388869d14c2196c18f81cf03d2174411d9265051a0a54218957d29aa12c402782f700a204ec08d80632b161f8440f8c110c7606aa027c10d0216031c02784e3085d00a632b802880ff05c417d4029872e008c02a865b0dae005caf8863500fe02e411d821914c2030c04f80912ab600a43c780e7015a0c74a6a960f041656ca05cd04f047609bc8358223063d027e10c823b05bd01fe31a839700aa196c00b802300fe0314af880b9013e298436b8d07075656e40f2957d0cb61744271850b2002464c217814503810316142924d03d2552c118826c8173005c9ad807f14c20e5c31a95f10dae19540489527015b195414295b919f6113402780c50f1e03f438f83a900a1024611f8090813f18d400b8473185e57c402a84cd0025024622880c280ff015432d807f04be535432b884c80ff18d400b8473012e4d6c0118397185e430c53095f100aa196c36b80e700fe0a5c32b92650862013c0098615099a11ac3f9886121f65a8431d811b176901fe31a839704ed008e1cb8635002e11ccaf880550cb61b143278023247e169ca3d842124625464a6795cd2d61018e8f78bd680470364983864f0c6a005c239839714c257c402a865b048a1b5c11d806314d20804103810f04fe027c13a807f018a008c0488143017206d432d841d052e14fc61791eb002618542668cc50c7e02b20a1c6c502ee556c125405185d64c140288176818b156c22b407f8cb657c420e829704024c1c29f86c50dae0f6c1eb824b028a01fc2d48c2f002613344d088610e7e327c2b2409f813e05c4a6a80c505e60f5c98291e6821f29a411d80d9260e1b1431a801708e60e5c53095f10dae49ac1378d8f013e05ac259845707b6142c0a2892c81b31b1431a80172186015432d93df2c49014e56b809c802f015432d8397002e050c61780d90a7614e40299041023602745b084cd06fa195c932810f0243142c76a4053802e036429c853b072e050c61780550cb6048404e8b6117ae1854266837d07ca20c432b8bdf24ca10c4abe80532c9e0632090c5390cb6046c09080b510aa2c4a090c53b2bbe004a06cc397028630bc00b805529ce4efc0c580d9029e196c08d8b6117ae13341be83e51f16406c7c140d9872e14bc34a868f277e539c0a1801700aa196c36b80d91032063c32b907724ca0484b12817f089638b429f8bd7192a2f7a0c5c143013a539c02a865b02fd050e00b818b00aa196c592853903ba050c5ed41dd80aa196c59285390a762d94aef8bec838302e45cf410f80aa196c1cb8635006646b4443846f24d5005e28b80550cb60e5c08780172082046c0a1401780aa196c0e08017164a042629d8012802f30bc08781c1021201548d186d7002e063c05a8121160d005e02a91a3002e2d32084c65724ca10c4087851700aa196c2db81dd068a1b5443a881b0a3214fc08441dd821e)) (q (ReplayFast.packedGroup 6 0x1422008c6db0021041e08f804481b705e4173817c808b03bc02280d3091902be1148c5b29aa02bc32680da81cf024c443818f2785036632d8992818f256c20d40c5845a161ca6182208183142c6b140a981a6350204fc667055d01ae15384e3002e30bc04f87290152031400b82a7048a031c6198bbd0c8a152c263839f1fd63eb4384827d0502064c0cf88971e22383c0358ebb1cf2409c13185d501823bcc3af89bf0f224a6a063c2a7052e468444288911c061d04063900b177e00fc1c0839f161251b41e083c5074a0ce42af8c3c818f468444690a90c3e09142638b3d13ba025c035828104fe3eb47888381073a3e34130816d02c23bcc75d8e790f7a4b8ca0c40c5802e2e1c5c48b5107020e7c322854b212a1c22054c017052e031c054888d110a2244424900b1c061d04062861301f22d5c1c0863d073e51b42da8662818b03145c78b55073e1002054c0c7002e0a9c122829729c203145c78b55073e152c7598fad0e123fac13e82810326226c788806b1d76212413181b7037202a433240c7802e036442c873d01ce13346d58615048a031c7d6810708660d541af836d1f1a39e4132816102aa01ac0ce8c22820f18541cf88931789039e30a889301890366266829721f65a844d0863d19b216a497680c7161e0e747d640c7899a36bc00b8245052e0a041418e0f00d6026413282271f1a10c406388592d420e0406240c7899a18543f6846a818b18f431f8bc4818309141b3836d1f1a3eb4132828100d5027e6178017054e0a5c775809f01822d8c5c391a316a903060608bbd2d8e2e6a060c297098e03047c48be68183185407c972510c1027e00b8eeb013e030426680c50c7e0e0468e40c5899a25f41c0932b1a3a223444285e90c7621247018edf172a2684b278b028183184c32b86d90476015c5a4854107024cac4468885109243b470185190bde10c42f38edf14d6198c3308af116ce16acb3e8b4e813f027c5a88b5f01731504098409f813e25f45cb409f848a468421984c70c3e223444290a90ff643b470189dd0132027c1c0854710be128424f8bdd0bd20fdc76f9003162d027e21986e480d7333c6f44067886618fc30a90a90ff62124427846b231a091c07c403b94da4bb4801811707b2540a011c4ef005d005643a815310e5000e2bd80230076005403394cd00062b5460686190dc20ad4445968322522ca408b8c00800715ec011803b002a019ca6684d9088a18a4b599261147214fc1fb93b1239a167c053816b02e2000c57780b90c325a0c445860908d22d742814003a99a15ec22c806b13fe280c54280e70ec2027c7478e831d52362c001406b856a15ac30c86e12d061f0c4428761018228ba033c53b24c1005601184590ad6005461780670c3a031455d806b15da08dc40e813508d2389c7c440c583ae0e240638701103e207406c917f0ff20d144fd80c50305031e4bc8975018e2f0a06cc1d7103a1ecc3ba4067802e293c50d8a830e0243b406c40158076008c00a806715762f1430c92ee80cf008c01d8015243a00ec2bd802315de3034380881f103a208c8b087b30de2041c542861d24ea16a40858b4700ce2bbc1598a8527aa498c183933282174bb461682372d39041e57780a7299a042c08787fd168d005644290ed002a30343808bc4802b2214876806b11161ecc2bd8015020e293c053810d039e043e153823b1e890436053857b25d2042c19d8b0e82170a9c11d83a51e8a41dcb064107910a43b4035888b0f661c0453380a7070a0a9c11d8f45039e41dc961960d074a2ca200ac88521da01ac1c7801480d75c1456a40158c32222c4049633110a380c87687b3111a45fc03587012b762b544dd81d7094e00541f183e112de0ad411b9333027a4ba409f82dd0d0a0c1c092810a80d7186444588092c66221470190ed0f6622348bf8abb12f2075c253801507c60f8407e8107020a25bc11b933300d64ba47718685060e020408541078f660ad416e40fd820e13d2073d33f15dd03661a287af100a21ccafb84f30afe1b52063c1d70c3a027cb0040ad853a2efa01dc03b0046031c056829d14360ad42b580e7150502b60568ad5007602b450d82370046031c308856b01b2008c01d80ad018e286c07e82b914221a2408b8ae326d6216c4048469061903f62b58aed01cf16dcb2940d9957610f4380863f211d02b6011803b018e02b415a8bfd14ce18442b580c110ae03e4527811714f216aca1840c1a1da1e243808a4f022e1afc53c40ad86fa008c01d80c70c2211640eb87770ec2058c41287a30f4e16e42dd83431006202439f88f9015a030407e89bb0a82158a056c4590af6036405681330e5103661cc853b01b2491406ecf3921923bd206cc1f3055e3b32063c57b08b22ba453f8e7313e227bc30e809f2c02045204fc163046e0df415a856b05320a6c06287c524c60f8c1f087b50f5e03f48bf8e030f12041c771917506ee039c04f813d0eaa1e6c06c8734818b0a6c14c81630c3a0ecc1a1933301fa1f241f194aa815b15ec01b80dd219208c41178ee51f3e3d3c2db857f09f20b5404e403b815a186418b8023014e005c05686190e5200ec1c086e1111e1cfc44290ed1116202431b8517174e031416885610dca13cc26284311db90316053803b179101ae03595bb056a2aea056c0170046029c05685170e52) (q (ReplayFast.packedGroup 6 0xdfc31183950b320afc060850b2a1252dc3d18edb0a160dfc11b836b0356056c0ab82fb02565942012ce5313bd007600e80250335007600e86a90c5a30bc2a480e50aa2226423488372b52589c2384025803a1aa43168c2f0a920094b6f88990aa10096af88039072a30bc2a480170066142cb9381bb14ae0e7c52e837f1eee06dc0dc8f910286067c0d281a71ce20b04728401d985e007401880b1050a1bfc1ca83250a1657c401c86bb0a92005c01991d7226a469cac2899914ae264440288090562073c0e9900b0fca20ac17d87f70e0e141428080250ac615840ad84130762011473840b1806257c401c803303762f5a018c3952be200e400b80b1006211e2058c6bb009744d4ac28999101a0ac40e7887d244e0bd2018d5f10072188c1ca8549272a01641cf823714ba0dfc25c813906720efc8bf9651058d007600e8c2f0a92005c04e804b242a00c2025c01d013a30bc2a493950096152435d939500662b0c55f8a8b073e1c1c44c8469106e57b444085a902662b02025cc2f003a1aec2a490370096201418640698996128424e80b1292d007600e8c2e80972044234881b11321b942f38068803b1aec2a486ff00661b5c05b80390c6614ec0e38453003a40dc0da84c5100a13cc1ee8cb70902442cabf855d0a16012a0e3c2c9032f00cc01640b785921aec2a48017006600b421b892f23ae114c8dd8ffd084a02dc00e903708f20edc22f8461059a17a486d4183aaa604ae1db8182823b32f40e381d1076a0efc791407da3460452018c03108f100ce03e80330dfe1cac29c8eaa80fb00cc37f849500fa00cc1cf846700660e7c6178627032e02742a486bb016a4a045448899241211a441b8ab30a0a22045ae8ab10d5213da03ec033185e066c24d8039028e01f2019cc2f028e00cc03e81470a7200cc31984490dea04ac39540338a72005c0958197006604742718c07015a3f746a48f34823b189c2398bc301ca2aea019c12b03d600cc0f684c7086604748f780e515b900ce0f5812b0066131c0f6cb8d01ca2aaa019c12b0a72478c395850b0066378c7ee867304e500ce28591e31fba19cc01991ac826f1aa4316813683d704ac24a40ad815a293a093c4d5171903fe7f287151f5503c611b837f0c7e132c14e909b0c2e216443190270f4223743a0922b06e25544219843b087e0f1415e82bb2cde100a054c4072071026e142809c81070dfc3dd403180621bfc32d837f0339011e2668c2e806318f41bd803129ba0162018c39f046e0dec14e86170c7a016c07f913908ba4b5c9a380310b52215c1e083c501064bb484d80f101a6049c04d84190eaa367c61c92f3008e1e0c4e080a90b3507a62b693d080e30cec03841e5aade339484c41e1822e15720eec6c31d71050e1d194c5205220ba09bc40d0b3a536a09ac547144904ae2ac81470a72039e1d5901281cb03941a280e70daa16a484c91ad039e0f74afb95dd0f6d039e43a87b101ce0f7440384f281cf0394ab881cf2bed00562a0801481cb0394164802d03ce02d42a080152021039629c8345056a142c35a8db1256d02462858fdc8117039436b80e723c64ef40a19098805b024409a81630b52022c09b92ed005a2f7c0958bec826f0e0c15a8e9d1632498c9f29174805b16a401692ed18ae2f7a045c091026a058c2d4876103ae1874a8b8d4f2c0216b4045839d052e076409b8b1725da2f720ecd5ff1b2104d60488bd7026a4cccb0487c6826b2f1c122839f073a2f6c02c800f005a2e4c5ea84cb0c7e4044601829d26be198a048c1350122076400b96bf14b507660ec801714a2295400683f31485076600b87212bc202d4510411fa4ba0fd4a64811e82570e7c0954135802e11e2017c135019a0764121802e83ab18fc84d41d186720dec1dd8cbc838f32f474d83b1076e3c62058c0f90162569a0e1c6b10a8a24bc60482b1206e0ce417b88052c2107069a590c90cf906ae2858e70823b47bc60f4059823a2cc458f81ab00b22cca0d5c11d16622c7c0d5800f160e47cc57b950f01722c4a0d5cb1f0a8e071a08ec11d165a070459987210c4e430c28581aa83832cbc0e18b13163e30242a486b5023a243448881c1002a5cb400e83b5124224da0e1c6ff032e12545838c7f151d070622993151626065c58341ab965e47e4547411d823a070c598411d963e2cbc08e8b3303821b1432781ab0a7e2e4442d801708f2300c14e80f9038f003c58341c3823a2ccc0078b0700ae2c7a0e0c1ab0a7e04745998b2b001e15645838b1f1626132c21e8427165d06ae58f811d1666003cb128b070d8a142c2a38b2f0cb62cac2e885af1fe904760d5801708f2117457b8633023906ae5988145828a2214a70419d8e561eea0a2d00b073e18f47cd405980b2051457b405980b206720a2c145033b4e145894145a342223c39f8145160e15242b084c52c3d051634381e080b311240fd94570a6e2c1c29f8ec70c8a1aec596814509e6016431495e2831b1cb4409418b9c76157c7104183875e3aa20bfc34d069e01320aac4d90d2d054e1cd9382829f222c44c9016828b2014404900b1116405a037c65b00dd050e33c81c6826b0b14796405380a63bc201ec03d1d6104ce36495010a0104c635d85450a020eb440885e7200d04961cc8a190f75047e9a4901b0d05046e1c0946c821b196c143410b8d36) (ReplayFast.packedGroup 6 0xbc01980e50a76307c15a803914f630ac2b687dd026a20340128bc2807303941648017081a1ee428586af0d92073c6d8923d168900ce07282c9002e1c84019850b00721b142068b770a7636c4b0c95e100b100e639080e50066142c01c853b23c6238c608839b056a36c435f8b208073039400b8b7f0d7e0cbc0068b528067005c23c86a9219628f2017c0e5059200b400b8459005e11e409b8a75056a07a2017c02d2356208c378881d01ca00bc390864900660ad4999917507364e0c8948b36806720fc1cd9332805f00b48d580e50592005c01780330d92103460f4033805a46ac40e80e518560ad4894402f90461bc40729175168900860098c2f003a00b4017803300960084b638c1a804330bc00e802d009646ac40f8849103a00bc00b8459002615042b584a3007229fc4d98a2f004229e40338117149d00e601691ab103e00cc00b838900a60e2414e8038809730bc00e8013005e00cc072802d171a012c60f405394fe306c15a823702c615ac2d4961916824bb461386bf22521e243d187c70f5e463c99983b324c500ce07286a9006635745c6403381ca00b4b638114805f30bc00e802d002603942a080170a16045403e96c702123fbc7f987151f5e00bc0298f39053a00ca029d3bd01ca04541648017011644540f280911eca3844268834306820ed42608ebd02d237aa017c0e5002e00bc0068bac805f142cb63810901ca005c0178033801a292a017c2c903ae0a7406e4013805e0274617801d005a00bc04d8013002e0e540198f070a160454b6381091c1628f2019c50b072a30bc017809b00260074016854100662e348d591d7103e208c60f86f120821cacb6296c9098a2f0c32590410e5645fc00b8a83171a188c8ba837f046e2d14b4b867503063b6a019cc2f003a00b40178013036a150490c8b8c805f004c617801d005a00bc0298033235620744048469106e00c635a803080670e54142850b185e0074016801700662904192854106fe08dc60a80b5057e0054aba8339058e0bdc0e7810302ce13d47fe8ea9101617841df87a480670e54142801700663c1c7bc80831475014e617801d0026142c017802d002e00cc0298aab154a3de43248071103a1c040068a9a80e3189c35a8017101220dca8484f30d9e2a840e0857f1df1014e617801d0d6a00b48d5881d101211a441b8031ac4e0c32017c02d0cb65b1c08480330a163fcc7bc872a802730bc00e802d0a82005c319853b2be200bc35491e30062196c05186b50e56142c009864f0d8a5be42d495ed1fde36c4a5b887327be1f947d7830b0029004e32d853b23c61cacaf880170026468c0068ab2802714ecaf88541002e18ec2d7881507f6004c4598a0a8027196c8f180130e5500c6af8809d005e1aa4af8863308b230bc00e802d0a821ad401888f711f602d4b6f8015103a20ac3808a48806314ec35495f10c660f7c05a96df152620743809548805f57c4617801d005a00c456e80a300a62b64390802e80a71ad42a0865b00e2216c41b807300a61b3a039c64f0d8a2e42038c01708f20a7460180f9001a2ac2018d5f10a7618cc617801d005a150400b803101461ad4b2483f326ae21ec43a887307ba212440387e5257a141420783cd00e20ff43f187670e6e13d2038c021116613148858a0a809757c40014031abe20274af88c2f003a00b40018017001a15ac01787212be214ec3198ab51e3a2b7c01883d3152500c636292ed2b66400c103807323ea417c2258482805f14ec755402d802e00cc017802d0c6614ecaf88031157e283456480a300962b0c47183a71d91012e14e86b52c920fcc2db935710f62ab41ee88491d1a442a018d5f1032d00b60178033005a00c201cd17f1092463c2f496a0806300c40178039002e00cc0258bd714ae2d8408a84cd226a47bc40585e71092426a025c72b00663de201cc0330e422d945ed8ac917da0e540254031805e005c0198031007201c43139547023e2afc54e850b01d101c6019885500e20d4c74e96dc80e300cc1ca85f10f7601c408a8b5f17aa012e35a804a80e3005c019810906fe11e4aef825c807300bc0e3402d859200b2018c02f00662d94018802d159100c6017803317b6005c52d83952a8e2fa489a83e51332133440587bb215209441b7402f806600c45f68031016200bc01c8033056a0b2400b8a5700e2192409b8bdf0ada44a4b0c87c71632054c999407180662d8400b8a57022a215405b8b1880730ad41be82c90d5218b400b803300e21c8452b8b61022a08dc05b803916320c0c8948bde80e300cc5f6402f8d5200cc8658bed0592005c35483eb0c5a00cc36b872114ae045414e80710756195c58c86c704060c0c6e9802e816300c405180310162005c0198a5717da02745b0850b06fe1c841ca8115099a0a7409091231e4902de1bf8237053a3b7c3a187c9039e212484c85a9134102c631690c3013900c6354803301ca00c486591e32082513c285817302ea05b473f8e3f1bde3bdc022c08113c500c6072862d002e00cc018853b2be22834564837f046e1c8456195b5053a2a2c36380450b52581430b917f1092554407c8665012e3a945564045802e00cc0728a0d235a42640e280c70b4a22cc560403180663de40184039853a1e8c42d876d2df62682018c6b501ca1aa431680170066296c5b28ac91d42)))) (q (q (ReplayFast.packedGroup 6 0xce4b43410f81a22b24084838117d207cc3dd839114b6595c58e818117c60a74a70888d22fe08dcaa88097021e17dc01d4181821203445648be9070207cc3dd839114b60a742438bec821f025c5b28bcd1b8251ec4a290030c762f8a068c109030208d42f185e901a22fa4978888d1116212441b8bed1d420d14b17967d17c5034632d81810472178c15a823314b604241c5899f13462fb41a286e1111622443d987412bee0b6c0e7810f014e2d940fa821b0786034410a812305421eb43d587911cce076a0fac1810466296c5f681090716178c370888b056a3a842f6839b2c1a49b4b3d41818466296c084838b03021ed444692f117d22fb4afb90cf039e08bc5b24181821206040e781f517d24bc4116888a83eb073c422823314b604241c5823d1dbe26fc58e839b0c9a0a9cb06911d03ea59ec05f856d173a190cb2a8b6517da08243599032847b1f1c116c7b32bee2fb20c0c109071608b40c089be845b212415a823314b604241cd850f047608f45f492f1045a2f8c894888a845b0424309950d022e08b211ec109021e58340ca80a72cf62e745b2856d0c865952119c10907160b2412280e9031908be053810e845b18fc5ce418d83fa1eea06dc14701b5008e36d80230035025612180948007000c0c640bd800602f203bc00300ed08ae0018286821b000c086412f800604ba114c0031d29089e00183228447000c7694221800653aa0d7c003035d087e0018e2a843b000c3a5421780063602109c0030d19083e0018cc6841b000c4b0420b80064d8a104c0032e110816001954c8403000c8c541ff800625c20fec0030e4d07de001872c83e7000c39441ef800625b20f6c003133507ae001899683d3000c61041e7800627fa0f2c003129507760018b1a83af000c55c41d3800630720e8c0031501071e0018b8a838b000c5e041c1800630120ddc003179d06e60018bea836f000c5f041b180062b9a0d5c003164d066e0018bfe832f000c606418980062c320c1c003168d058e0018c2882af000c5a14153800630d20a8c00316dd053e0018ba48293000c5db4143800630b209cc003167d04de0018bbc8267000c5e2412b80062e3a092c003186504860018a84823f000c5cd410980062fba082c00317cd03f60018c2481d3000c1cc40e580062bba06ec003158d031e001853c816f000c5aa40b180062e1a051c00316c5026e0018afe8123000c554408b80062e02044c003147d020e0018a5880fb000c526407380062992038c00314ed01b60018a7c80cb000c5ec406180062de202cc0031dd5014e51b81b0809f1064719404b89ba0d2a019c0032b41002661780330a16012cb4183850dc6222c44290ed056a44a459b804f0d5e1aec5a286d90c9e018402985e10c3e186431086e515fa016400c8009163101861c286e31116202427983dd111e1cfc4428e0321da0ad41b8912d0bde00643728b1916222bf4b90906d16165ad402c405387361c7c2ad85591616159c58c404f870a1b8c445888f0e7e0ad475788691632177c2f28db10a6e01b457e8b452e42003c585404b806600e61c286e31116202427a810509e603f43fc82b5106e11a428586b5059657b4aba856f0a0e17b42ef80c11b62105c1a380890ae205d40b68c5319d2020443c40338006027401c8033016a2a5c0f3804f052607bc025404f8006027405a8a97205a013c34a809d016a079c35a888b101211a41868d4b1d91013e04e80b5007200cc36c804f03ce014c032806100b101960018a970d6a18641f48f8526fe2a2476785a90292121413c946280c3000c0278629013a02d454b81e7007200cc32496df103a222c80486df1dfa178400486e51d91014e001809d016a2a5c0f380390066013c32486b50d1e1b14767856d1f0a016431294b72dbe207444590090dc6468477e8365150e00249ec8ec8809f027405a803900662a4c5468003152e015c025c00f151100e6001809d1d32013c6174033816a2a6200cca230032000c5178a2d0d7600cc01c8a2e806740645104019803228a400780328033012c51080191455012e3248541001a287c515843d0602289c36291c28033000c5168019143a07bc02540198032012e0068a1e8033151c025850b0031012e2a380530a6e012a029c0030c9228b4362805300b22fe490e40538d8a054432485c5005609e45c885fb10565a12025c003145a07bc50e8629144e10241fd850b1fa100e60018a2d0a921aec0a38039143e155c0fd8a1d0f9e053c30f81b508d2495c282839b1b8500e60018a2d215a227439f88970e7a226440485492e4e1b7c2b084f3143a183c26283dd089246ba019ca1f0006015c516402f82460622012c85513be00bc3268629004a1572017c9df005e08ac030402f85a23fea016c003024900960a38064804332840d4401d8a8e15045cc40178686572a009c9370ac1000e617801d005a004c0108025000600bc0728541002e00cc8eb8a3c806730bc00e802d0026008401281d70712000c01987210a1619241648627002e15ec0e08ee102da075c3b08e8480670394390802f0a1619241648627002e15ec0e0854123ae334477a402f8c920b2431380170af61c840e0856b01ca150429d850b1dea075c15a800d2bc2292c0ee8a2a80070094164800300590096072802d002e00bc0198b8d004a0e245414025805a) (q (ReplayFast.packedGroup 6 0x406002802c81d704bc3dd40d3848a00b2002c3ab073600145f983a503f200dc08982811bee03ac2628101041604840f38197030603c43dd84cd0eca04cc09581b50d2e4eac0694101898a37dc03981012c3e04c40638e1700b711746b8805a820318f4080820e826318f4423853f0e12226c44b889f22fe2124813874101ad01ce26280730996133403e80892c3e1a5c04183f7026103ae10b80eb0c7a185cafa8662849b36d42ea4205824201cc0418921011107e600283a5053a03ae00c80b503a100161d5839b01d607e431e800483f30e9414e8bfc81d70eac12680eb074a2ff2075c3ab07020e6c6e782370fa62fcc01b87bb04fa0a048d982f1110a0aec15c8e0301d60dd40e783c50782081468f81731e2e07e470b424d8c7a0e6c002c005213e0e9400c424b8d7e0c3209dc0fd1abd035606a8178812f040c09d8097018e05e2124c6bb0a92130a123c13f10a908164488741110a380c1b883c105622622058c0090409029632d80b080db0294036404b809601b2056c65b015905560aa806c833b196c0ce40038cb6000a04fc65b013d06560ca806c80030004036402b805601b2121d20900d9032e065806c80b3196c02c424199ea01b211fd6b300d90326064806c847b2714036407980f201b211cce4b00d9084e32d8212846b196c98042338cb632fa117cd3100d908b6ac7806c84570e34036421b8b1201b2108c65b114907dea83806c83e75bfc03641c18cb61dfa043c08700d906c61e5806c835f5a6c03641a9a39a01b20a6c14d00d903d607a806c8317447c0364181a1d201b20bfc65b1069057e2e2806c827f196c0fb413d8cea01b209cc64b00d904de324806c824b18ac036411b8c5201b208ac62500d9044e32d85d2820b19e403640fd89b201b2071c2a900d902f633d806c806b0df401a40558a8e0152059c56324fa20ac5ae928280db01b461780bd0166038c5f483810dc622148058e0302be046a071c06d185e02cc05e815f214220a40f98381270a0fbc3dd85e1086210f4b4194f50ac22b4c5df8b41036a131409d83a5017e28e406993ad035102ce0bf822b017a01b461783810dc6221487680e301662c5a071d68300d902f602c80e3017a01b4617968316820e040f986e311161b6c0a3803b074a14a4894850b1f6a0dac73f40e380da30bc1c086e31116202405e84f307ba5a0c5a081f3111e1cfc574802d056a2c448948b8925165c8408b8bbe817b01b461783810dc62214701900b0a92046a059c701161102c631b8ced01c6122a036c0b300da051c082406d80da02f42a780b080db02f403680b184560492036c0b302760e7c0898105135a48ac0368379056a06c405e81152502481444c889710e611a440d851f086e02c402f818b038102f609b80b30276044c082854d087a147c40e8821106e227481f8125017a06c48088114817b02f409c83a901be042c00180fc8227051c059c0bd027202cc0bf8124816707042a4839f0dfe07cc0c080bd027202cc0828557074a3eea059c0bd02721bfc0e086bb0a920e7c383889f0e82226423481f30302123c49080b1074a02fc73a8d831c0e04f409f818f016601b43af837f0ee6294c0898504831702f409c8115257a57b41fb85a924e606ba0c0c39f0d7604dc32285530e16226423481812a3604520c0c0bd02720fdc1fd900301f904b635a886726aa20442d49201257902f617f80bc823b062c71a404d809a07dc8d4404d835a19247ff871f19421a7434d804d023a30ba026c12d04220d4c9828c710099047628581ad0c923ffc38f869d19420bdc874811d040a0604020411d870243a408e8679257500860ad8020842b0ad407241a18342387a104c4cd099602da0fac08f02ae2c64a7d8b0a83b7031c7f741d98482090c01141818cf204720a0c38102820ea40c086492b62295c29f96430d6a1b1c234883720221b4c98c8a0c830305040bfc1f710a90506b41801881ff03fc7f3410f818e02646f840d386f63b047f180d31b723fcc2e7853f02c205cc0ba8e7f1c7e37bc040814108061d44087875b1cc6510c0d18e1482831164a3d8498821f1d543b48d9d01de1d543a887730ef612240a086c305663a2439289a881a3460c8ea8880814b30bc28580b5038a151c05281b90ab22e8a052c6c3185e1c0440e8301000e058c1fb86c5294a17140e9856b1d11024e033882c809f31cc0278fe0804b07f40128b1d0572143c084838101a22b243dd8391225a296a012c10f02120e040688ac90f760e4452d8093052e19345f680a50cfa07643128bdb0b5a0092052c0d1159204241c087bb0722296c5f69009111620dc08785a9004a2f6cb4d8be30d661b3a012c0d1159204241c087bb0722296c804888d22c2024c14b8621021e32042c183dd039e00947fc8b64804b193415f8629004a0294340822509be05fa049c09317c62fb40849009111620dc07581cf0d66043c0688ac9050a0604a4d888117b50606084900923be222a049c181021e08dc0848621070203445648285006e46cc446917f209a2f6c9769161046e091408483810b52024c7e0922916c9060611b81090c42034456482bf070246cc446888b22fe20dc12981cf03b5043e084838101a22b245f481f329c21eec4458391106e296cb2b8237053a2c7425a8037057e073c0c08be325da024c08781db844a) (ReplayFast.packedGroup 6 0x445f9802d000a08ec022804706e6013419d8b0f270a2c12026c381265622443a0888b0f66223485482db05b20f041e181cf052e06d484b8007012e0d7469784cd213e2bd2023c39f073a2c3a022c23b07024cac4458837074a01149c29011178501161c0932b111a21243098ba70c7a0e7ca8690d51741008e309831680230014001c10d0005001602c804d028e0e045f9819d0722001402284350022011c01b802302d2305a023c391008e2ebc9228ff2808f512c7f94023898a0e0432e829d1072120412783dd1a8d00460228147086a2fcc0268381033a0e4400280511a96515c3528023032206fc0b281690382027c00840239a9613b434d8147086a0e44002804701b60b94050817f004600dc19b8235039a4c12023c33d0466359a022cbf3009a0e040ce8391000a0b240a385170a6e05b40ba8173008e01148129486808b39e475d8de9008a38e2023c537008e001a026c04d0096001c023838100b206745f9804d009609140a38517009e0a7c028816d02ea05cc02a8e7925f237a202ac29f17e6012c122948701b2437402a8fb5028e145c6f780991cfe4b6497b80ef034237d202ac14707364092028c147086a02f2027c381006e096c1338d1d00961b6c31c80c3089e01aa026c13f0059012e9178b110846029c22485370db6051c6a581fb0d2a1a6c4ab80a500de017c06a402782a61ad4026804f089e1b6c01e8139028e5c6c2ab86950d3613b42778027022a06c40618143009615b405d94b7010e0852013c00703d22b3c1f280271f8d013e0fe80c71fe501360998547000e00f4b9080551056050c0a98243042d00f6007803d0a1601340278133290e151c00384cd2e423684049404f8152001cb638108809b003c10b403d832e003e0078007021a0ea4ad9853f0ab2015c01e8007009e1b1c32b804d103e0832026c61500a20e4c0cd403d800e003c02b95b30ab214fc03080070c2a569c2d492ed21f60a5c32b85590a7e0434a43804d03aa018c11d808f018e00f41db8cb480c7020c2b4807080c3216442b881b0fea0da41fb90032356217c0db4057ab661564086814f2d8e047a007cc2f00ae142c003810d0ab20844007405780ae06ec0318007099a01840ee4063821a088202bc0570a9a1504086814e80c30e74086803c80af001c02b96c70355015e1ce810d009a00f2027c433086e047a007c04f0389001e02b815100f204ac003810d016e003c2ac91a30145003e02b815100f204ac003810d016e151ca43804d00c5001e02b80790256001c00780b5038d001e02b80790256006c05180b7000e0c04045400780ae01e409581c70d6a02dc00d80a3012201840af95e507ee001a048c07900ae04ac3628151038e006c05181370db215ac06883d3012200ec04d40d1856a04b205ed4871fcd02a60a38557022e1e7202bc05700f22e3405a8b0100ae01e45c686b5070240b4745888b0b52202441b92ed20222e0c55580d12c0e0a145bd81152d29015e1c0805700361b8c4458837185e02a4b13888521da2d84380807716a502a602b8c2f0702006c371888521da222c41b80c7026e003c05483a92b6214fc28587c31f5e0ed4aba8b530e022d82054caf10e022bca02bc6130702043402b8b4b00b22d244498159110a1bc487686e50bde3b7c1238af080af01643098057062e2d6203cc39f00f2092461740798dfe01e41114089a90e01347d6407982a21bfc09380792d7e024203cc07901460b24054839101c60222054c1510386071a03cc1c702a2152437f81fd057e0e7c940889908d220dc03c8089072202a40c681250a1655d4ad48243017a3ed478a833907720444194823b03be50ec01b407982a215240e3839f2502227c3a08897204e226441b8469113621248bf86db0d621bfc0fe828503ca035c28086cf0b52142c12180bd1f6a3c54045832911020fec10c8061016e09f427680790435038e0518151073e228c40b880d05fe247444b90270fe2033e344830c81530e4409f80a90f7502f641b84692a3657b41218595011502a61cf838106f6071c10f86b1275e547c15f889900c220dc92695332371023e0c88193052101ee2a4895e809b0824109404183fa02f201ec0c7290e03fa001c003008200f4617804d234602d46178149002a0f9a026c6c50099013e05a8188809b04fca5d4003808200f4113811f23c2000c0db40418082015c6174041807a010405a8b030d8e0ea4a70888b2c0e2fdc5ca4041807a30bc05a891729c2223c39f888521da222c2348ec30d6a150428d850529ea17042df81070ac100f601e810d0c2604fc1c088552d0607d2001c3a9000500f60dc808f021a468c0e2402783fa04fc00dc5590036051c285813722f2009c1d5871f260e404c0d6869b039614cc911803d2b2a4c1403d832709ca038c11c403d809a05d46179307026e1c7c34e8181007a0904074403d835a32841558175044a413c496813d020a013c020803d023a0ed46278eb71ba239a461d80cf0439009e000800c8037051c073816d0226006c3528167004e02a4097402782ce044c352802701530ea491c40278226142c054401b8226051c013850b0db214cc22a816701d6006c09780a987520d4c05440eb8d3a1b1c388923901d5044e0a3850b026e1c7c7ff90130d3a059c0b6923906a604bc054c0b11e95012e305804b0151))) (q (ReplayFast.packedGroup 6 0x5c400d4013800a07f400c850b0026006c0b78e40803700144674013800a07f40d2817102ea006c718400f801e00a400281fd0346004a014c00503fa0072011cd9f0ece50640148d9c801f001400c81fd001e067c0cc8e471cae39940b0801b87620632007c00500360634011850b000a05d4007402b800a003a011c50b000a00640fe8ec1000a040c00c817903fa39fc00281fd015600644768def000a03b4042812303fa008c28b92d91b4a00a612282c90059008e06384591ae100762858e6280370014081801903fa0dec0bb817b003606947238e431a360ef401b801d0eae58d200eccc105920b5c0578e488037001400c81fd003639ac1d88e74803700140fe83612e910066002801102da06340c3819303fa142c7da83611cfd005e002855c8027142c70a4011800a142c007c1fd1fe5003636d8115011a030a000c1470aae0002004c8890b3d001600793bb0006002400d8005001a06e40e283010456058a006c00f2776000c09b83a91ffe14fc0048c2f05fe006c35a800d03de07fc009811e801b000c09b800f07523ffc29f8009185e006c002800d002208ac0db4011957a289417485a9056a019492680dc801f30bc00480030036089c0078017001e002400183ab00d9003e61780090006006c11385410a16156c03a81da801b003cb7440058012000c00d80190372001435a800d05920ad480880e910ea0304433400d8022000c00d8009001a00640dc86b5026e56c429f8c2f05fe02ca008c0090006006c00693bb0032047c0dc81372b6214fc1d486c7003a037406f801103ee042c0db40118032007441580090006006c00693bb023e30bc09b9721000e56c429f80110ac10076001801b0012003400c93bb023e020c61782b50ec204d403281af036d0046001801b001200340dc81372b6214fc17f80dd003a0ce4aba887510e6201c3f28010803b003406f8285098a000c08d850b07521b1c00d86d91e0211fc06680fb07aa167a00cc003026e0034ad8853f001230bc9dd82ff003207bc0ff81c50d6a004e0078015201e207441580b32062004a00ccc2f001a002438086ef060220740078163040e000c0e886d90056074c01d87610139003e41b84691012003a006c019001a002400e8023103a208c41b86f12c4e45d40e84023985e002438080b50389007600480030036089a00cc00d185e0024001801b03ba005e0c48701103a2024234883702ae003e8088030801330bc03b800f002e0024b418b0a8013003c001801b002e2e6400482c90db20bfc1c086e311162024234824b00762ed200bc0090592003c001801b026e005c71680b5205a222cad8880908d214fc008401780120b240144009802e003c001801b026e006404e8381056a23fc4458885111e20248768e030e7e007427987c3130a44a42b08eaf0dca00241ee8007176a131435785ef0862579c101811b045606bc97693a10b3e26fc5258bad027a0edc7654019802e0e04371888b106e40440144017801e000c00d8aad00722e62007c0030036003c00e800300361b641c0964308d2005c05c832117be4bb401d822b035e16a404e8141094e2f5a00bc003003602e4b418b18801f003c2a383812c8611a440496830592004627a8b5d2b51003e001801b0a8e1ad41c086e32c862214234883721da1b4cb2380b104860c848088ac0800b0e040194003985e00140018bf3001e00440168121042e142c0a988b31b7a00ec0a14011800a003c01e8003009600948d180110265003e002839f009a00bc100915b112e206c813800f00461c0400b85e30c2a18444df800700ca017c06e4017873e0134002802f0402456c44b881b00062fcc44d800f00461c0481388990f6621243fd863d01f20a5c00b95d5008d005e07c829f03d60dec1c8801901ba0ad400b806906e5008e100839f023e011401181d70722070c0e2400f873e08048ad889f0e82225c813881b113621248bf804f053a185c06b800f03fd013e03e8701010500be026839f00062fcc002802f020202fc703805b040a01cc04c8fb91f5a11ec6f0402f802200ba026c04d03f600ba026c39f00062fcc002804d02023ee429b8088809b0014763839f00062fcc0258089074a08a2023c4cb000e521c6d58066808b15140d9402f9bb2001a007c1e303d607b4078808280070014007950f0005008e2f385ef056a0df41cf8d7f06e100662f7843d137e0372008c245017e04345f98046800b00140088145004a008c002801100320514012401980220e040ce8bf3000a011400c80d3005a013405f8047009e05d40ae816902de385c7408ec5005e3902027c10f018e385a026c019008a00445f9802d01a602fc4be8007008f029c634818e803301140088381033a184c1648391185e4e14374888b101211a402396830032045c1258a78808f0e04309801117e60114374888d22fe0a7411b803704ae00445f98381033a0e4405f80051ade3fcc70a80c708b253ca022c011070206740228391008e2e9c0798a44808f00441c0819d008a0e441648613270a1ba4527888b110a08dc40484691c063b7c0678011270a0e0430986e9110a380c0ce80450722293c11b8edf161e2fcc0568037046622443a0888b000a1fc402383c91ade2f0c4e4969903c22ee2023c3b529e901160088045155e4e1455d404587024cac4428e03056a) (q (ReplayFast.packedGroup 5 0x5d43e987b3047600d2006cc2f000a003c008800d004a000c1c086e3111620dc4be95ed000e16a40f94011800a0e0461785490d62001400885dd212a1c0a008c0050dc222148058550801702c4b69400580220012004c0030272046c0c581f301fa0554004800b04621e644554005985e00142a48013002a142c7da8ec11fee067c0d381a51cfe017470a4015985e00340078015044e00142a486bb0e0e225c40d889908d2142c8d585011f6a007c00383f7034e131434b40158006001411385451146208411f9031000d004e0068031000a30bc0088fb9032615247fd4011873e0012006c00f00060006000802d00065c6c276869b0d4a155c0a38435089e000409c86db017e08f40ec870501ea0034024828f01c241bc04a817500fd00160108c2f000a142c0134005800a07ec0074005985e142c00280c70055001600180130a82046c0088fef002e03f409c910b07ba13cc406887d00325a440024011802600cc0b98011072200542cb80030236003c00e81f3018a04ea00ac2ff0029004600982ff0022005400e91f7003100ce018801305fe00cc00ac33900320054aba4033803a0612004c44500121a5a018c0c7000600c407e800e806300c40b58003037e06f400e800f027208bc0d480cb276100c60b58003037e06f40c880c70236005c09c80fd088a06a425e93b1019200160028040804f0014013402f800a01ea012c005004900a60028bfc804700144fa4021800a085a00ec00503f9006e0028b44803300140a94013800a0422008c00501c9003e285800503fa00440078ff68023001400782d10a16515c0038147185e454400981fd0a8e15240998bc31fe636e473f8381219e187c35a8081031a222c30482cb02da278c0084013800a07f4009850b1bdd004e0098005001e07f48884013800a07f461785470a9204cc1c0850b031a05d47f94011800a07f477b400f800a00440098173031a07f4285815b001e00642ae85171d8239fc00e8d9a8027001400d850b0022003c088801903fa000c2ae85170db6051c29b852300260dec0bb8e7f003a014c0a69068803b00140fe81a7049a3852009c005002215740a385170036003c08880190a1604640fe818d02ea39fc71f8def0102008c6d287710592324c17f833b2dc9003e00281fd001e004c0cc8e1f02b63992009c005001e07f400e8005003207f40d28013003600840bc81290aba35e40be81790006036c0f88c5d045a03da010c0050036004c0fe850b004205cc71f4021800a07f40d18019034a142c0c681770086157401086db0a4207243e68d16803700140fe80191ded004e00281fd0032142c0098e2302de) (ReplayFast.packedGroup 2 0xe800f00060004003800d000a003c9c38009007e2c62004d38707021eec008839114ae045c0a58bde800f0014617800d0016003c01283810022045c05f8009005e493c003401180060654016400b800a003400183810f76006c01182b9225a00a40928391013a1b8c005901d1116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39356 : (runProg 6 (evenMask 217) (s39356,get4 s39356 0) p39356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h43 h44 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u93 := (R u29 Z1447 29)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s39356 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z950 87),Z4730,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1803,(R Z5846 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2744 117),(R Z6996 u44 44),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R Z5190 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1970,(R Z6098 u64 64),Z1970,Z1970⟩,⟨Z2909,(R (R Z7394 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨Z1344,Z5453,Z1344,Z1344⟩,⟨(R (R u43 (R Z2210 u41 41) 43) u44 44),Z6370,(R (R u43 (R Z2210 u41 41) 43) u44 44),(R (R u43 (R Z2210 u41 41) 43) u44 44)⟩,⟨Z3230,Z7576,Z3230,Z3230⟩⟩,⟨⟨(R u79 Z732 79),(R Z4623 u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5700,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R Z2581 u58 58),(R Z6598 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3469,(R Z7743 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5094,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5862,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7077 u44 44),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3950,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1205 u23 23),Z5357,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2001,Z6162,Z2001,Z2001⟩,⟨(R u121 Z2942 121),Z7442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4366,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1374,(R Z5489 u112 112),Z1374,Z1374⟩,⟨Z2322,Z6438,Z2322,Z2322⟩,⟨Z3292,(R Z7642 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1560 32),(R Z5733 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2661,(R Z6653 u44 44),Z2661,Z2661⟩,⟨Z3528,(R Z7775 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5137,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2817 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,(R Z4180 u124 124),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5392,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2028,(R Z6232 u64 64),Z2028,Z2028⟩,⟨(R u57 Z3014 57),(R (R Z7482 u44 44) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4500,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),Z5505,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u43 Z2402 43),Z6493,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3339,(R (R Z7684 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),Z4675,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5750 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2684,(R (R Z6697 u46 46) u64 64),Z2684,Z2684⟩,⟨Z3581,(R Z7807 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3831,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5174 u112 112),Z1113,Z1113⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R Z7285 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5409 u124 124),Z1317,Z1317⟩,⟨Z2072,Z6314,Z2072,Z2072⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z7526 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4534,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u29 Z1450 29),(R Z5684 u124 124),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6546,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3386,(R Z7719 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z897,(R Z4700 u124 124),Z897,Z897⟩,⟨(R u42 Z1720 42),Z5830,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2724 53),(R Z6855 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3639,(R Z7835 u44 44),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z967,Z5076,Z967,Z967⟩,⟨(R Z1816 u107 107),(R (R Z5850 u112 112) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2749 117),(R Z7017 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1174 87),Z5316,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z7416,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4340,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨(R u43 (R Z2215 u41 41) 43),Z6390,(R u43 (R Z2215 u41 41) 43),(R u43 (R Z2215 u41 41) 43)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7593 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4630,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1511 32),Z5704,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2607,(R Z6610 u44 44),Z2607,Z2607⟩,⟨Z3477,(R Z7754 u44 44),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5098,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R Z5866 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),(R Z7117 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z277,Z4142,Z277,Z277⟩,⟨(R u87 Z1215 87),Z5361,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2010,Z6178,Z2010,Z2010⟩,⟨(R u121 Z2977 121),(R Z7448 u44 44),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4482,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1385,(R Z5493 u112 112),Z1385,Z1385⟩,⟨Z2332,Z6450,Z2332,Z2332⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7651 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4651 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1598 79),Z5738,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3534,(R Z7782 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,Z5143,Z1081,Z1081⟩,⟨(R u117 Z1905 117),Z5990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),(R Z7214 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4188,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5396,Z1288,Z1288⟩,⟨Z2033,Z6250,Z2033,Z2033⟩,⟨(R u121 Z3040 121),Z7501,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4506,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1413 32),Z5655,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u43 Z2407 43),Z6510,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z4682 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5818 u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2696,(R Z6708 u64 64),Z2696,Z2696⟩,⟨Z3594,(R (R Z7814 u46 46) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3837,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z5178,Z1118,Z1118⟩,⟨Z1947,Z6050,Z1947,Z1947⟩,⟨Z2893,(R Z7302 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z387,Z4300,Z387,Z387⟩,⟨Z1327,Z5414,Z1327,Z1327⟩,⟨(R Z2081 u112 112),(R Z6329 u44 44),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z7541 u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4542 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u29 Z1458 29),(R Z5688 u112 112),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2507,Z6558,Z2507,Z2507⟩,⟨Z3415,(R Z7725 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z908,Z4708,Z908,Z908⟩,⟨Z1741,Z5834,Z1741,Z1741⟩,⟨(R u53 Z2729 53),(R Z6873 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7840,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z5082,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5854 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R (R Z7027 u44 44) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1179 87),Z5322,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1981,Z6130,Z1981,Z1981⟩,⟨(R u121 Z2931 121),Z7425,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,Z4347,Z493,Z493⟩,⟨Z1361,(R Z5481 u112 112),Z1361,Z1361⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6406,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3244,(R Z7622 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z740 79),(R Z4637 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u78 Z1543 78),(R Z5725 u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,(R Z6626 u64 64),Z2613,Z2613⟩,⟨Z3491,(R Z7760 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5127,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,(R Z5870 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2786 117),(R Z7144 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4161 u112 112),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1235,Z5367,Z1235,Z1235⟩,⟨Z2016,Z6194,Z2016,Z2016⟩,⟨(R u57 Z3000 57),(R Z7456 u44 44),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4487 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2346,Z6470,Z2346,Z2346⟩,⟨Z3318,(R Z7666 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z756 79),(R Z4660 u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1609 32),Z5742,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2672,(R (R Z6673 u44 44) u46 46),Z2672,Z2672⟩,⟨Z3564,(R Z7788 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z5165 u112 112),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),(R Z7252 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R (R Z5400 u112 112) u124 124),Z1299,Z1299⟩,⟨Z2047,Z6266,Z2047,Z2047⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7511 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4510,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1441 u96 96),Z5659,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2415,(R Z6518 u46 46),Z2415,Z2415⟩,⟨Z3372,Z7699,Z3372,Z3372⟩⟩,⟨⟨Z873,Z4689,Z873,Z873⟩,⟨(R u65 Z1689 65),(R Z5822 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2713 u124 124),(R Z6788 u44 44),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3614,(R (R Z7823 u44 44) u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5182,Z1125,Z1125⟩,⟨Z1951,Z6066,Z1951,Z1951⟩,⟨Z2901,(R Z7357 u44 44),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),(R Z4304 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5443,Z1331,Z1331⟩,⟨(R (R Z2131 u106 106) u107 107),Z6342,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3199,(R Z7552 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z696 78),Z4547,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5692 u112 112),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6574,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,Z7730,Z3424,Z3424⟩⟩,⟨⟨Z915,Z4719,Z915,Z915⟩,⟨(R Z1762 u106 106),(R Z5838 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6880 u46 46) u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3675,(R (R Z7844 u44 44) u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5086,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5858,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z7034,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1193 32),Z5326,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1986,Z6146,Z1986,Z1986⟩,⟨(R u121 Z2936 121),Z7434,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4358 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1369,(R Z5485 u124 124),Z1369,Z1369⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6422,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3259,Z7633,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z744 79),Z4642,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5729 u124 124),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨Z2635,Z6642,Z2635,Z2635⟩,⟨Z3500,(R Z7764 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z5133,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u53 Z1881 53),Z5958,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2806,(R Z7162 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4172,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5371,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2024,(R Z6214 u44 44),Z2024,Z2024⟩,⟨(R u57 Z3010 57),(R Z7475 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4491,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5501,Z1394,Z1394⟩,⟨(R u78 Z2384 78),Z6486,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R (R Z7678 u44 44) u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z778 32),(R Z4670 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1617 32),Z5746,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2678,(R (R Z6685 u44 44) u64 64),Z2678,Z2678⟩,⟨Z3570,(R (R Z7793 u46 46) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z5170,Z1101,Z1101⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7273 u44 44),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4282,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u58 58),Z5404,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2059,Z6298,Z2059,Z2059⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7520,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4524,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5680 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u79 Z2443 79),(R Z6530 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3380,(R Z7707 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z885,Z4694,Z885,Z885⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2717 u124 124),Z6831,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3619,Z7830,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1156 87),Z5186,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1961,(R Z6082 u44 44),Z1961,Z1961⟩,⟨Z2905,(R Z7387 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5449,Z1338,Z1338⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z6354,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,⟨Z3207,(R (R Z7560 u44 44) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z700 78),Z4551,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5696,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6582 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7737 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R Z938 u23 23),(R Z4726 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1771,(R Z5842 u112 112),Z1771,Z1771⟩,⟨(R u117 Z2740 117),(R Z6945 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3683,(R (R Z7848 u44 44) u64 64),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z954 87),Z4731,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1813 u107 107),(R (R Z5847 u112 112) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2745 117),(R Z6997 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3868,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1164 87),(R Z5191 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1971,(R Z6100 u64 64),Z1971,Z1971⟩,⟨Z2910,Z7401,Z2910,Z2910⟩⟩,⟨⟨Z440,Z4326,Z440,Z440⟩,⟨Z1346,Z5456,Z1346,Z1346⟩,⟨(R (R u43 (R Z2211 u41 41) 43) u44 44),Z6378,(R (R u43 (R Z2211 u41 41) 43) u44 44),(R (R u43 (R Z2211 u41 41) 43) u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7577 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4624 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u29 Z1505 29),Z5701,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2582 u58 58),(R Z6600 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3470,(R Z7744 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5095 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),(R Z5863 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z7081 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4126,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1209 87),Z5358,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2003,(R Z6166 u64 64),Z2003,Z2003⟩,⟨(R u121 Z2943 121),(R Z7443 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4368,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,(R Z5490 u112 112),Z1375,Z1375⟩,⟨Z2323,Z6442,Z2323,Z2323⟩,⟨(R (R Z3311 u112 112) u124 124),Z7643,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4647,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u29 Z1566 29),(R (R Z5735 u112 112) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2662,(R Z6654 u44 44),Z2662,Z2662⟩,⟨Z3530,(R Z7777 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5140,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1891 53),Z5978,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),(R Z7187 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4182,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z5393,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2029,Z6238,Z2029,Z2029⟩,⟨(R u57 (R u43 Z3015 43) 57),(R Z7484 u46 46),(R u57 (R u43 Z3015 43) 57),(R u57 (R u43 Z3015 43) 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4501 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1406 32),(R Z5506 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2403,Z6494,Z2403,Z2403⟩,⟨Z3341,(R Z7686 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z833,Z4676,Z833,Z833⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5751 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2690,(R (R Z6698 u46 46) u64 64),Z2690,Z2690⟩,⟨Z3589,(R (R Z7808 u44 44) u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3832,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5175 u112 112) u124 124),Z1114,Z1114⟩,⟨Z1943,Z6038,Z1943,Z1943⟩,⟨(R Z2883 u64 64),(R (R Z7286 u44 44) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4294,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨(R Z2077 u112 112),Z6318,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z7527 u46 46),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4536,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u29 Z1452 29),Z5685,(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6549 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3388,(R Z7722 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z899,Z4702,Z899,Z899⟩,⟨(R u42 Z1726 42),Z5831,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2725 53),(R Z6864 u44 44),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R (R Z7836 u44 44) u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5077,Z970,Z970⟩,⟨(R Z1817 u107 107),(R (R Z5851 u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2751 117),(R Z7021 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1176 87),Z5319,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R u57 Z2927 57),Z7421,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4344 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1353,(R Z5461 u124 124),Z1353,Z1353⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z6394,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R Z3237 u61 61),(R Z7604 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z737 79),Z4632,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1513 32),(R Z5705 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2608,(R Z6614 u46 46),Z2608,Z2608⟩,⟨Z3481,(R Z7755 u46 46),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5099 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z5867 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2783 117),(R Z7123 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨(R u87 Z1218 87),Z5362,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2011,Z6182,Z2011,Z2011⟩,⟨(R u121 Z2979 121),(R Z7449 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4484,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7655 u44 44),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4653 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5739,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2667,(R Z6669 u64 64),Z2667,Z2667⟩,⟨Z3547,(R Z7783 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z5145 u124 124),Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z5994,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2835 117),(R Z7226 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4254,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1291,(R Z5397 u112 112),Z1291,Z1291⟩,⟨Z2038,Z6254,Z2038,Z2038⟩,⟨(R (R Z3050 u107 107) u124 124),Z7502,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4507,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1418,(R Z5656 u112 112),Z1418,Z1418⟩,⟨Z2409,(R Z6513 u44 44),Z2409,Z2409⟩,⟨Z3355,(R Z7692 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R Z4684 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5819 u112 112),Z1659,Z1659⟩,⟨Z2699,(R Z6710 u64 64),Z2699,Z2699⟩,⟨Z3595,(R Z7818 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3839,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,Z5179,Z1119,Z1119⟩,⟨(R Z1948 u46 46),Z6054,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2895,(R Z7306 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),(R Z4301 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5415 u124 124),Z1328,Z1328⟩,⟨(R Z2082 u112 112),(R Z6330 u44 44),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3196,(R Z7542 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u78 Z693 78),(R Z4544 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u29 Z1459 29),(R Z5689 u112 112),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6562,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7726 u44 44) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z911,Z4714,Z911,Z911⟩,⟨Z1744,(R Z5835 u124 124),Z1744,Z1744⟩,⟨(R u53 Z2731 53),(R (R Z6874 u44 44) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3671,(R Z7841 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z5083,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5855,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z7028 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1180 87),Z5323,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1982,Z6134,Z1982,Z1982⟩,⟨(R u121 Z2932 121),(R Z7429 u44 44),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4350,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,Z5482,Z1363,Z1363⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6410,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3245,(R Z7624 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z741 79),(R Z4638 u124 124),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1544,Z5726,Z1544,Z1544⟩,⟨Z2622,Z6630,Z2622,Z2622⟩,⟨Z3493,(R Z7761 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z5130,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5871,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z7153 u44 44),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4163 u112 112),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u57 Z1239 57),Z5368,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2018,Z6202,Z2018,Z2018⟩,⟨(R u57 Z3001 57),(R Z7460 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4488 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨Z2347,(R Z6474 u44 44),Z2347,Z2347⟩,⟨Z3319,(R Z7672 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4662 u112 112) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1611 32),Z5743,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2674,(R (R Z6674 u44 44) u46 46),Z2674,Z2674⟩,⟨Z3566,(R Z7789 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,Z5166,Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R Z6009 u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7253 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4267,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5401 u112 112),Z1300,Z1300⟩,⟨Z2053,Z6270,Z2053,Z2053⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),Z7512,(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4511,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5660 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u43 Z2418 43),Z6522,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3373,(R Z7700 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z877,Z4690,Z877,Z877⟩,⟨(R u65 Z1692 65),Z5823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2714 u124 124),(R Z6792 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3615,(R Z7824 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3858,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,Z5183,Z1126,Z1126⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨Z2902,Z7362,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z5446,Z1335,Z1335⟩,⟨(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),(R Z6346 u64 64),(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨Z3200,(R Z7556 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z697 78),Z4548,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5693,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6577,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z7733,Z3425,Z3425⟩⟩,⟨⟨Z916,Z4720,Z916,Z916⟩,⟨(R Z1763 u106 106),(R Z5839 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2737 117),(R Z6882 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3677,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5859,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z7035 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1196 32),Z5352,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1995,(R Z6150 u44 44),Z1995,Z1995⟩,⟨(R u121 Z2937 121),Z7435,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4360 u124 124),Z546,Z546⟩,⟨Z1370,Z5486,Z1370,Z1370⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6426,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3260,Z7634,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z745 79),Z4643,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2639,Z6646,Z2639,Z2639⟩,⟨Z3501,(R (R Z7765 u46 46) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5134,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1883 53),Z5962,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2807 53),(R Z7164 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4174,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5372,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2025,(R Z6218 u46 46),Z2025,Z2025⟩,⟨(R u57 (R u43 Z3011 43) 57),(R Z7478 u64 64),(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R u32 Z1395 32),Z5502,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2394 78),(R Z6489 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3327,(R Z7679 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4671 u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),(R Z5747 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2679,(R (R Z6686 u44 44) u64 64),Z2679,Z2679⟩,⟨Z3572,(R Z7795 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,Z5171,Z1104,Z1104⟩,⟨Z1925,Z6022,Z1925,Z1925⟩,⟨Z2859,(R Z7277 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),Z4284,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u58 58),(R Z5405 u124 124),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2060,Z6302,Z2060,Z2060⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7521 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4526 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5681,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u79 Z2447 79),Z6534,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3382,(R Z7711 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z887,Z4695,Z887,Z887⟩,⟨(R u65 Z1703 65),Z5827,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2718 u124 124),Z6839,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3620,(R Z7831 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3862,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1157 87),(R Z5187 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1965,(R Z6086 u46 46),Z1965,Z1965⟩,⟨Z2906,(R Z7389 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z428 65),Z4311,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5450,Z1339,Z1339⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),Z6358,(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨Z3208,(R (R Z7563 u46 46) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z701 78),Z4552,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨Z2560,(R Z6586 u46 46),Z2560,Z2560⟩,⟨Z3441,Z7739,Z3441,Z3441⟩⟩,⟨⟨(R Z940 u23 23),(R Z4727 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u43 Z1782 43),(R Z5843 u112 112),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u117 Z2741 117),Z6968,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,(R (R Z7850 u46 46) u64 64),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z956 87),Z4732,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1814,(R Z5848 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R Z7000 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1169 87),Z5192,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨Z2911,(R Z7406 u44 44),Z2911,Z2911⟩⟩,⟨⟨(R u42 Z450 42),Z4328,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1347,(R Z5457 u112 112),Z1347,Z1347⟩,⟨(R (R u43 (R Z2212 u41 41) 43) u44 44),(R Z6382 u44 44),(R (R u43 (R Z2212 u41 41) 43) u44 44),(R (R u43 (R Z2212 u41 41) 43) u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7586,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4626,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u29 Z1507 29),(R Z5702 u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2585 u58 58),Z6602,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3471,(R Z7747 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5096,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5864,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z7087,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4130,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1211 87),Z5359,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2005,Z6170,Z2005,Z2005⟩,⟨(R u121 Z2944 121),Z7444,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4470,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1376,(R (R Z5491 u112 112) u124 124),Z1376,Z1376⟩,⟨Z2325,(R Z6446 u64 64),Z2325,Z2325⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7647 u44 44),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5736 u112 112),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2663,(R Z6658 u46 46),Z2663,Z2663⟩,⟨Z3531,(R Z7778 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5141 u112 112),Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z5982,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R Z7197 u44 44),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4184,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R Z5394 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6242,Z2030,Z2030⟩,⟨(R u121 Z3036 121),(R (R Z7485 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4502 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1407 32),(R Z5507 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2404,Z6498,Z2404,Z2404⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5752,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2693,Z6702,Z2693,Z2693⟩,⟨Z3591,(R Z7810 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z5176 u112 112),Z1116,Z1116⟩,⟨(R Z1945 u46 46),Z6042,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2884 u64 64),(R (R Z7289 u46 46) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4296,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R Z5412 u124 124),Z1325,Z1325⟩,⟨(R Z2078 u112 112),Z6322,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7530 u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4538,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u29 Z1453 29),Z5686,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6550 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3412,(R (R Z7723 u44 44) u46 46),Z3412,Z3412⟩⟩,⟨⟨Z901,Z4704,Z901,Z901⟩,⟨(R u42 Z1729 42),(R Z5832 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2726 53),(R Z6868 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,(R Z7837 u46 46),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5080,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5852 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7022 u44 44),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1177 87),(R Z5320 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),Z7423,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z478 78),Z4345,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z6398 u64 64),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3242,(R Z7617 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z738 79),Z4634,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1515 32),(R Z5706 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2609,Z6618,Z2609,Z2609⟩,⟨Z3488,(R Z7758 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z5100,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5868,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),(R Z7127 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4148,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1224,Z5365,Z1224,Z1224⟩,⟨Z2012,Z6186,Z2012,Z2012⟩,⟨(R u121 Z2981 121),(R Z7452 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4485 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1388,Z5495,Z1388,Z1388⟩,⟨Z2344,Z6458,Z2344,Z2344⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7656 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4655 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1607 32),(R Z5740 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2668,(R Z6670 u64 64),Z2668,Z2668⟩,⟨Z3550,(R Z7786 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5146,Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7233 u44 44),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4256,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1294,(R Z5398 u112 112),Z1294,Z1294⟩,⟨Z2044,Z6258,Z2044,Z2044⟩,⟨Z3061,(R Z7508 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u79 Z638 79),Z4508,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1422,Z5657,Z1422,Z1422⟩,⟨(R u43 Z2412 43),(R Z6514 u44 44),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3357,(R Z7693 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z859,Z4686,Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5820 u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2704,(R Z6712 u64 64),Z2704,Z2704⟩,⟨Z3596,Z7820,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3840,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R Z5180 u124 124),Z1123,Z1123⟩,⟨(R Z1949 u46 46),Z6058,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2899,(R Z7342 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z392 1),(R Z4302 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5416 u124 124),Z1329,Z1329⟩,⟨(R u121 Z2126 121),(R Z6334 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3197,(R Z7547 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z694 78),Z4545,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u29 Z1461 29),(R (R Z5690 u112 112) u124 124),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6566 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z7728 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z913,Z4716,Z913,Z913⟩,⟨(R Z1760 u106 106),(R Z5836 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6876 u44 44),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3672,(R Z7842 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5084,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z5856,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨(R u87 Z1181 87),(R Z5324 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1983,Z6138,Z1983,Z1983⟩,⟨(R u121 Z2933 121),(R Z7430 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4352,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1364,Z5483,Z1364,Z1364⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6414,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3247,(R (R Z7626 u44 44) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z742 79),(R Z4640 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u78 Z1545 78),Z5727,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,(R Z6634 u44 44),Z2623,Z2623⟩,⟨Z3495,(R (R Z7762 u44 44) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5131 u112 112),Z1023,Z1023⟩,⟨(R u53 Z1877 53),(R Z5872 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2788 117),(R Z7158 u44 44),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4166,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5369,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2021,Z6206,Z2021,Z2021⟩,⟨(R u57 (R u43 Z3002 43) 57),(R Z7473 u64 64),(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4489,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨Z2382,(R Z6478 u46 46),Z2382,Z2382⟩,⟨Z3321,(R Z7674 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z758,(R (R Z4664 u112 112) u124 124),Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z5744 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2675,(R Z6678 u44 44),Z2675,Z2675⟩,⟨Z3568,(R (R Z7790 u44 44) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,Z5168,Z1099,Z1099⟩,⟨(R u117 Z1917 117),(R Z6010 u44 44),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z7261 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R Z5402 u112 112),Z1302,Z1302⟩,⟨Z2056,(R Z6274 u44 44),Z2056,Z2056⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),Z7514,(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4512,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5661,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2441,Z6526,Z2441,Z2441⟩,⟨Z3375,(R Z7701 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z879,Z4691,Z879,Z879⟩,⟨(R u65 Z1694 65),Z5824,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2715,(R Z6801 u44 44),Z2715,Z2715⟩,⟨Z3616,(R Z7825 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3859,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z5184 u124 124),Z1127,Z1127⟩,⟨Z1957,Z6074,Z1957,Z1957⟩,⟨Z2903,(R Z7369 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5447 u112 112),Z1336,Z1336⟩,⟨(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),(R Z6348 u64 64),(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨Z3205,(R (R Z7557 u44 44) u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z698 78),Z4549,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5694,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩,⟨⟨Z917,(R Z4722 u124 124),Z917,Z917⟩,⟨(R Z1764 u106 106),(R (R Z5840 u112 112) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2738 117),(R Z6900 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3680,(R Z7846 u44 44),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5090,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z5860 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z7048 u44 44),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3885,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),Z5355,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1998,(R Z6154 u46 46),Z1998,Z1998⟩,⟨(R u121 Z2938 121),Z7438,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4362,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1372,Z5487,Z1372,Z1372⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z6430 u44 44),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3261,(R Z7638 u44 44),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z746 79),Z4644,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5731,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2648,(R Z6650 u64 64),Z2648,Z2648⟩,⟨Z3505,(R Z7767 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3783,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5135 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5966,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z7165 u44 44),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 Z323 87),Z4176,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5390 u112 112),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2026,Z6226,Z2026,Z2026⟩,⟨(R u57 Z3012 57),(R (R Z7479 u44 44) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u29 Z618 29),Z4496,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1398,(R Z5503 u124 124),Z1398,Z1398⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6490 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3331,(R (R Z7681 u44 44) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4672 u112 112),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 Z1620 32),Z5748,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2680,(R (R Z6688 u44 44) u64 64),Z2680,Z2680⟩,⟨Z3574,(R Z7798 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R Z5172 u112 112),Z1105,Z1105⟩,⟨Z1928,(R Z6026 u64 64),Z1928,Z1928⟩,⟨Z2878,(R Z7282 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R Z4286 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1313 u58 58),Z5407,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2062,Z6306,Z2062,Z2062⟩,⟨Z3158,Z7522,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z686 78),(R Z4528 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u29 Z1448 29),Z5682,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6538,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3384,(R Z7717 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z888,Z4696,Z888,Z888⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z6843 u44 44),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3621,(R (R Z7833 u44 44) u46 46),Z3621,Z3621⟩⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨(R u87 Z1160 87),Z5188,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨Z2907,(R Z7390 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z430 65),Z4312,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z5451 u124 124),Z1340,Z1340⟩,⟨(R u43 Z2206 43),Z6362,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3209,(R Z7566 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z702 78),(R Z4621 u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5698,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2573,Z6590,Z2573,Z2573⟩,⟨Z3443,(R Z7740 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z941,(R Z4728 u124 124),Z941,Z941⟩,⟨Z1788,(R (R Z5844 u112 112) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z961 87),Z5073,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1815 u107 107),(R Z5849 u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2748 117),(R Z7008 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3874,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1172 87),Z5315,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z7412,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4338,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,⟨(R (R u43 (R Z2213 u41 41) 43) u44 44),(R Z6386 u46 46),(R (R u43 (R Z2213 u41 41) 43) u44 44),(R (R u43 (R Z2213 u41 41) 43) u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7588,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4628,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u29 Z1509 29),Z5703,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2602,Z6606,Z2602,Z2602⟩,⟨Z3472,(R Z7749 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z5097,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5865,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R Z7113 u44 44),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4132,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1212 87),(R Z5360 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2008,Z6174,Z2008,Z2008⟩,⟨(R u121 Z2945 121),Z7447,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4472,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,(R Z5492 u112 112),Z1377,Z1377⟩,⟨Z2328,(R Z6448 u64 64),Z2328,Z2328⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7648 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4649 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u87 Z1597 87),(R Z5737 u112 112),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2665,Z6662,Z2665,Z2665⟩,⟨Z3533,(R Z7781 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,Z5142,Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),(R Z7201 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4186,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2032,Z6246,Z2032,Z2032⟩,⟨(R u121 Z3038 121),(R Z7500 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4504 u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u43 Z2406 43),Z6502,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3352,Z7689,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5817 u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2695,(R Z6706 u64 64),Z2695,Z2695⟩,⟨Z3593,(R (R Z7811 u44 44) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3835,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R Z5177 u112 112),Z1117,Z1117⟩,⟨(R Z1946 u46 46),Z6046,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7292 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z384,Z4298,Z384,Z384⟩,⟨Z1326,Z5413,Z1326,Z1326⟩,⟨(R Z2080 u112 112),Z6326,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z7538 u64 64),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z691 78),Z4540,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u29 Z1455 29),(R Z5687 u112 112),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6554 u46 46),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z7724 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z905,Z4706,Z905,Z905⟩,⟨Z1735,Z5833,Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z6869 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3649,(R (R Z7839 u46 46) u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5081 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5853,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z7026 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1178 87),Z5321,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u121 Z2930 121),Z7424,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4346,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1359,Z5463,Z1359,Z1359⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6402,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3243,Z7620,Z3243,Z3243⟩⟩,⟨⟨(R u79 Z739 79),Z4636,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1518,Z5707,Z1518,Z1518⟩,⟨Z2611,Z6622,Z2611,Z2611⟩,⟨Z3489,(R (R Z7759 u44 44) u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5101,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,(R Z5869 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2785 117),Z7128,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4160,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1234 u96 96),(R Z5366 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2014,Z6190,Z2014,Z2014⟩,⟨Z2999,Z7455,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4486 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1389,(R Z5496 u124 124),Z1389,Z1389⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨Z3317,(R Z7659 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z4656 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1608 32),Z5741,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2671,(R Z6672 u64 64),Z2671,Z2671⟩,⟨Z3563,(R (R Z7787 u44 44) u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3805,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z5147,Z1090,Z1090⟩,⟨(R u117 Z1911 117),Z6002,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2843 117),(R Z7237 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4265,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1296,(R Z5399 u112 112),Z1296,Z1296⟩,⟨Z2045,Z6262,Z2045,Z2045⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),Z7510,(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4509,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1423,Z5658,Z1423,Z1423⟩,⟨(R u43 Z2413 43),(R Z6517 u46 46),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3359,(R Z7696 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨(R Z1680 u41 41),(R Z5821 u112 112),(R Z1680 u41 41),(R Z1680 u41 41)⟩,⟨Z2705,(R Z6730 u64 64),Z2705,Z2705⟩,⟨Z3613,(R Z7822 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,Z5181,Z1124,Z1124⟩,⟨(R Z1950 u46 46),Z6062,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2900,Z7353,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z398 1),(R Z4303 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,Z5417,Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z6338,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3198,(R Z7551 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z695 78),Z4546,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u29 Z1464 29),(R Z5691 u112 112),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R Z7729 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z914,Z4717,Z914,Z914⟩,⟨Z1761,Z5837,Z1761,Z1761⟩,⟨(R u53 Z2735 53),(R (R Z6877 u44 44) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3674,(R (R Z7843 u44 44) u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5085 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5857 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨Z1984,Z6142,Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R Z7433 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4354,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1368,Z5484,Z1368,Z1368⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨Z3258,(R (R Z7629 u46 46) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z743 79),Z4641,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1546 78),Z5728,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2634,(R Z6638 u46 46),Z2634,Z2634⟩,⟨Z3498,(R Z7763 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z5132,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u53 Z1879 53),Z5954,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),(R Z7159 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u87 Z317 87),Z4170,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1244 57),(R Z5370 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2023,Z6210,Z2023,Z2023⟩,⟨(R u57 Z3003 57),(R Z7474 u44 44),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4490,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,(R Z5500 u124 124),Z1393,Z1393⟩,⟨(R u78 Z2383 78),Z6482,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,(R Z7677 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z777 32),(R Z4668 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1614 32),Z5745,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2677,(R Z6682 u44 44),Z2677,Z2677⟩,⟨Z3569,(R Z7791 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z5169 u124 124),Z1100,Z1100⟩,⟨Z1919,(R Z6014 u46 46),Z1919,Z1919⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7264 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4272,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z5403,Z1305,Z1305⟩,⟨Z2057,Z6294,Z2057,Z2057⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4522,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1444 u124 124),Z5662,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u79 Z2442 79),(R Z6529 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3376,(R Z7704 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5825 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2716 u124 124),(R Z6828 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3618,(R (R Z7826 u44 44) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3860,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,Z5185,Z1128,Z1128⟩,⟨Z1959,Z6078,Z1959,Z1959⟩,⟨Z2904,(R Z7376 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z422 65),Z4309,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5448,Z1337,Z1337⟩,⟨(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58),Z6350,(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58),(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58)⟩,⟨Z3206,(R Z7559 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z699 78),Z4550,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5695 u124 124),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6581 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R Z7736 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z932,(R Z4724 u124 124),Z932,Z932⟩,⟨Z1765,(R Z5841 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z6916 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3682,(R (R Z7847 u44 44) u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z5091,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z5861 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z7052 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3886,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1202 32),(R Z5356 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1999,Z6158,Z1999,Z1999⟩,⟨(R u121 Z2939 121),(R Z7439 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4364,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R Z5488 u112 112),Z1373,Z1373⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z6434 u46 46),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3263,Z7641,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z747 79),Z4645,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5732 u112 112),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2660,(R Z6652 u64 64),Z2660,Z2660⟩,⟨Z3527,(R Z7768 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5136,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1887 53),Z5970,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R (R Z7166 u44 44) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4178 u124 124),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2027,(R Z6230 u64 64),Z2027,Z2027⟩,⟨(R u57 (R u43 Z3013 43) 57),(R Z7480 u44 44),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R u29 Z619 29),Z4498,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u32 Z1401 32),Z5504,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2401,(R Z6492 u64 64),Z2401,Z2401⟩,⟨Z3337,(R Z7682 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4674,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u32 Z1623 32),Z5749,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2683,(R Z6694 u46 46),Z2683,Z2683⟩,⟨Z3575,(R Z7803 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R Z5173 u112 112),Z1108,Z1108⟩,⟨Z1936,(R Z6028 u64 64),Z1936,Z1936⟩,⟨(R Z2880 u64 64),(R Z7284 u44 44),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4288 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5408,Z1316,Z1316⟩,⟨Z2068,Z6310,Z2068,Z2068⟩,⟨(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z7525,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4530,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u29 Z1449 29),Z5683,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2463,Z6542,Z2463,Z2463⟩,⟨Z3385,(R Z7718 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z895,(R Z4698 u124 124),Z895,Z895⟩,⟨(R u42 Z1717 42),(R Z5829 u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u53 Z2722 53),(R Z6847 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3637,(R Z7834 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3864,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1161 87),Z5189,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨Z2908,(R (R Z7391 u44 44) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨(R u43 Z2207 43),Z6366,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z703 78),(R Z4622 u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5699 u124 124),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨Z2576,Z6594,Z2576,Z2576⟩,⟨Z3446,Z7742,Z3446,Z3446⟩⟩,⟨⟨(R Z942 u23 23),Z4729,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1797,(R Z5845 u112 112),Z1797,Z1797⟩,⟨(R u117 Z2743 117),Z6992,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39356 ok39356)
