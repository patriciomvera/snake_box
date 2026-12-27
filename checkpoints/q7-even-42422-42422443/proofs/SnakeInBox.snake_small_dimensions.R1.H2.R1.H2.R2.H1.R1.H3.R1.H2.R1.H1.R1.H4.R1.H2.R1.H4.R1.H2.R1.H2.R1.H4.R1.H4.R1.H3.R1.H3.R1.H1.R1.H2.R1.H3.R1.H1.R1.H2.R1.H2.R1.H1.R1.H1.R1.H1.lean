import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810734797835190279) (lf 1044926383752790048) (lf 90117)) (node (lf 810740302977712260) (lf 8043735266125826129950) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 1035945568885309526) (lf 15638012103) (lf 15638012103)) (node (lf 202317522370640) (lf 990874390923231246) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1646745) (lf 963872583899070522) (lf 990906278237306916) (lf 1646745)) (node (lf 103915728511141) (lf 810743598760230958) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027423888) (lf 124807857881114) (lf 14027423888) (lf 14027423888)) (node (lf 3514795) (lf 936830091722440724) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 94564442800156) (lf 127555697360952) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 981883683135504436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 122059079245894) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473719) (lf 846759197344481302) (lf 3473719) (lf 3473719))) (node (node (lf 18143888236557) (lf 1035945568885194780) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 981886981670387770) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 6936696424625011425292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408231) (lf 936836688792256538) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138823) (lf 1035914784774340638) (lf 7674692299359418548256) (lf 1138823)) (node (lf 1035923583082487942) (lf 6641611587432091074604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 1022405085738827788) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 7674566188674247294990) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 9060712526) (lf 936839987327385638) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 918829987938271278) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 124809335013408) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 6789140490831622602772) (lf 3326223) (lf 3326223))) (node (node (lf 954846693886673028) (lf 98961281417244) (lf 127555965796412) (lf 954846693886673028)) (node (lf 9002857885867424759972) (lf 112156629106742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 14899970147) (lf 5973401625) (lf 5973401625)) (node (lf 3277119) (lf 990879889018322966) (lf 3277119) (lf 3277119))) (node (node (lf 17044242358287) (lf 6641611579735509680158) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 8486457149184428113996) (lf 1515697) (lf 1515697)) (node (lf 15638249640) (lf 999890386136907788) (lf 15638249640) (lf 15638249640)) (node (lf 3391859) (lf 96761184387098) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1613957) (lf 95663954444293) (lf 1044943975939096608) (lf 1613957)) (node (lf 12416589993) (lf 1035922479140749356) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 1022408384407977998) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443416757) (lf 990888684574605326) (lf 16443416757) (lf 16443416757))) (node (node (lf 96217938911371) (lf 117656670666838) (lf 7231970450385677025328) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 981880384600621102) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237829) (lf 1022420481317765168) (lf 121510599237829) (lf 121510599237829)) (node (lf 3408159) (lf 828743699457835028) (lf 3408159) (lf 3408159))) (node (node (lf 963853893275631750) (lf 918836583665713180) (lf 122060286918718) (lf 963853893275631750)) (node (lf 3825655833) (lf 117656066375734) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388194831515674) (lf 6789068428839538032652) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440975) (lf 990893083158052886) (lf 3440975) (lf 3440975))) (node (node (lf 1318945) (lf 918821190502891550) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 117654187327566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 990895281510252556) (lf 1941675) (lf 1941675)) (node (lf 3441021) (lf 118753161887770) (lf 3441021) (lf 3441021)))) (node (node (node (lf 335897) (lf 102263507337270) (lf 828752495550857252) (lf 335897)) (node (lf 12550758563) (lf 954857685714108460) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551566) (lf 1022431474555158548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 206715971371064) (lf 1044949472289357838) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 5436219409) (lf 837756396002066460) (lf 999913478297354288) (lf 5436219409)) (node (lf 3959873587) (lf 837768493180338228) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 120958628094008) (lf 1761367) (lf 1761367)) (node (lf 3359023) (lf 1044942875622146068) (lf 3359023) (lf 3359023))) (node (node (lf 12416393367) (lf 112158508154908) (lf 122060556255302) (lf 12416393367)) (node (lf 103366643826858) (lf 954865381221711930) (lf 103366643826858) (lf 103366643826858)) (node (lf 14967038111) (lf 1044917586317459468) (lf 14967038111) (lf 14967038111)) (node (lf 3440987) (lf 7969930271034297679894) (lf 3440987) (lf 3440987))) (node (node (lf 11476967587) (lf 8486340030305348829214) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 963886876812034132) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 127558113918988) (lf 8389500973) (lf 8389500973)) (node (lf 116557158711324) (lf 15571058714) (lf 116557158711324) (lf 116557158711324))))) (node (node (node (node (lf 286727) (lf 837756401035460638) (lf 7674638256163890004000) (lf 286727)) (node (lf 56628540153895) (lf 954849990743326750) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 1035947767908532314) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 747675606019424270) (lf 958547) (lf 958547))) (node (node (lf 1006739467) (lf 102263507681338) (lf 999917875538624548) (lf 1006739467)) (node (lf 130304007577741) (lf 963865983540707374) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 15235514394) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 127553281146900) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 837765192095219740) (lf 990906279579484216) (lf 12013723795)) (node (lf 101716973740181) (lf 1035926877187637300) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 120960238706768) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227961) (lf 972859988789903382) (lf 3227961) (lf 3227961))) (node (node (lf 33537051025421) (lf 1035947767908483100) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576082975) (lf 1035930175722520634) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 990879888347234316) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359083) (lf 127554086502426) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 810742499852582956) (lf 1044938478380875808) (lf 1597579)) (node (lf 3288670247) (lf 810742496161595436) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1044923084009897998) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835723) (lf 116557158809684) (lf 999906880556400678) (lf 112711552835723)) (node (lf 34637770743823) (lf 95663954706478) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933972369477) (lf 1022420480512458788) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277077) (lf 7674584206371291693076) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 98962757812252) (lf 1044949475376365628) (lf 1237015)) (node (lf 9002857885867424645268) (lf 117653516173366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 15571116254) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178821) (lf 1044925283570057238) (lf 3178821) (lf 3178821))) (node (node (lf 10551816850933027127310) (lf 7822203200455068467230) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4765294659) (lf 963882478765523020) (lf 4765294659) (lf 4765294659)) (node (lf 15638003880) (lf 7969786150348663422988) (lf 15638003880) (lf 15638003880)) (node (lf 3375481) (lf 122057602236442) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 1035923580733145134) (lf 1044949473497317408) (lf 581639)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1022425976594284558) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 990895281644470286) (lf 974903) (lf 974903))) (node (node (lf 783713206245908614) (lf 119853210615815) (lf 990895283926171696) (lf 783713206245908614)) (node (lf 1450033) (lf 95665833934894) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1022431476434206768) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 999900282278576148) (lf 3277089) (lf 3277089))) (node (node (lf 1677910037) (lf 981886979388424220) (lf 15571075134) (lf 1677910037)) (node (lf 34638710399003) (lf 6711672886) (lf 34638710399003) (lf 34638710399003)) (node (lf 999920078253867210) (lf 7305577262904345001996) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424597) (lf 7969840199041750106134) (lf 3424597) (lf 3424597))) (node (node (lf 53328528777241) (lf 981871586225602590) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747322053) (lf 119853210615886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859787) (lf 972854491232059404) (lf 1859787) (lf 1859787)) (node (lf 3383707) (lf 120959432949786) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 116557158711350) (lf 846766894060372004) (lf 1187975)) (node (lf 33538393350181) (lf 8486466138791496826924) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465229) (lf 124804636295190) (lf 5436465229) (lf 5436465229)) (node (lf 1711436586065756268) (lf 5903633724897170210836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940559) (lf 981871586225405980) (lf 122060556075056) (lf 14026940559)) (node (lf 12550840499) (lf 918833286473154612) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 972880880249536572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522863) (lf 990906277163565076) (lf 3522863) (lf 3522863))) (node (node (lf 14563877013) (lf 6443089948) (lf 1044953874765119568) (lf 14563877013)) (node (lf 33539064504349) (lf 1035930175722340410) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769312) (lf 828739301008424972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3318163) (lf 990910675344359446) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 7896125284738862252062) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789254) (lf 116554944217172) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 6124985643284297842702) (lf 1957999) (lf 1957999)) (node (lf 6442680325) (lf 6936714450018637217824) (lf 6442680325) (lf 6442680325))))) (node (node (node (node (lf 548875) (lf 86870478929950) (lf 1044931881311010848) (lf 548875)) (node (lf 88859811084653856798556166) (lf 981871586628550686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 126450683117664) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 936826793187557390) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 116557158711374) (lf 990888686185218086) (lf 9597722763)) (node (lf 130304812884109) (lf 95665833558062) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 981880382318559260) (lf 999917876880801848) (lf 46732801187861)) (node (lf 103916265447589) (lf 102259816349750) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 127558584238160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391803) (lf 6125039690877872898070) (lf 3391803) (lf 3391803))) (node (node (lf 33537050976269) (lf 8322285596) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179320012783646) (lf 963882476215320652) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 135805324288167) (lf 7231862344203410636812) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375473) (lf 122056796831770) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 94566926254124) (lf 122056528609312) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 810742499248603180) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 7305658328797149446158) (lf 958565) (lf 958565))) (node (node (lf 918828891447050372) (lf 116557293060180) (lf 1044949473899970598) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 954858784957300782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623764) (lf 936838890701586468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211543) (lf 747678906165018644) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 5234933788) (lf 127558114312252) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 126450682937398) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374647448) (lf 6493893502061884063756) (lf 119311374647448) (lf 119311374647448)) (node (lf 3342661) (lf 999890386807996438) (lf 3342661) (lf 3342661))) (node (node (lf 122606352326799) (lf 6862999530218191224862) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624729795) (lf 112158508351564) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 828739301411323916) (lf 909355) (lf 909355)) (node (lf 3473785) (lf 122058139172890) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 98964972617780) (lf 122060555943968) (lf 1630343)) (node (lf 3959775267) (lf 918828888426643500) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 124804502077460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023655) (lf 972855590743687182) (lf 2023655) (lf 2023655))) (node (node (lf 2214731791) (lf 8926494816) (lf 120958090723376) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 98961281433652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 124809469362224) (lf 134705007206549) (lf 134705007206549)) (node (lf 3260709) (lf 7969840197942238478356) (lf 3260709) (lf 3260709))) (node (node (lf 2214797333) (lf 102262903357468) (lf 999917877686108228) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 8322318390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060489244874) (lf 999880490532110348) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424599) (lf 891795194289569814) (lf 3424599) (lf 3424599))) (node (node (lf 10625756950164884619280) (lf 86869740535838) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 954875284410613892) (lf 126450683084878) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941613) (lf 1044942875085275148) (lf 1941613) (lf 1941613)) (node (lf 95666437472284) (lf 972891874627551258) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1187973) (lf 8321941509) (lf 1044938478649311268) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 94564711661612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465169) (lf 1022431474689376278) (lf 5436465169) (lf 5436465169)) (node (lf 14020088513050675347516) (lf 1044917586854330388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879587985) (lf 86869740339228) (lf 7674692312553558081592) (lf 11879587985)) (node (lf 12550824083) (lf 98962489589812) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 118753900298302) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260721) (lf 999917874464882708) (lf 3260721) (lf 3260721))) (node (node (lf 32437673631771) (lf 963886874261880860) (lf 122060556402776) (lf 32437673631771)) (node (lf 68723570860061) (lf 954865383906115642) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 936825693675929612) (lf 843875) (lf 843875)) (node (lf 3473761) (lf 127558248218646) (lf 3473761) (lf 3473761))) (node (node (lf 55528894341157) (lf 954849988058923038) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 116556554862676) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 1044916486940033038) (lf 7449927759) (lf 7449927759)) (node (lf 8926298140) (lf 990882088712699936) (lf 8926298140) (lf 8926298140))))) (node (node (node (node (lf 1138821) (lf 86867861291015) (lf 7969822190140798730272) (lf 1138821)) (node (lf 127005338427555) (lf 86869740879902) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214667) (lf 1022395190134030348) (lf 5302214667) (lf 5302214667)) (node (lf 2007267) (lf 127552878493710) (lf 2007267) (lf 2007267))) (node (node (lf 13624270987) (lf 8926298190) (lf 7674674288259443916838) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 837765196524503086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 1022425977802244128) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840616371656237060) (lf 95665833492508) (lf 936852081955291196) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 112155421147190) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 122060287008856) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522875) (lf 720658407912374294) (lf 3522875) (lf 3522875))) (node (node (lf 34636831121435) (lf 774706000950558750) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548473) (lf 112158508171340) (lf 1548473) (lf 1548473)) (node (lf 9076870068535266394310) (lf 1044925282898968588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3482023) (lf 122056931065882) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 95666437537838) (lf 990899680899006496) (lf 565253)) (node (lf 15637749927) (lf 954857684640120876) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 127558583681036) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566549) (lf 6936768483318561112078) (lf 8389566549) (lf 8389566549))) (node (node (lf 43433863667727) (lf 117654187327493) (lf 7674674293757002055728) (lf 43433863667727)) (node (lf 96218744414351) (lf 8486466139891008454702) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 1022425978204897318) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326231) (lf 7674638249566820237332) (lf 3326231) (lf 3326231))) (node (node (lf 118208171548823) (lf 6442893340) (lf 120960238354494) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 116556554731574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 7674638250666331865110) (lf 3342663) (lf 3342663))) (node (node (lf 122056529404054) (lf 810734801056595998) (lf 122056529404054) (lf 122056529404054)) (node (lf 55531042021443) (lf 116554944118862) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 999900281741705228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3219847) (lf 120958896013338) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598023) (lf 98964972765236) (lf 7674638258362913259556) (lf 598023)) (node (lf 11611234443) (lf 94564443078700) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 1022418280415428628) (lf 44535523139655) (lf 44535523139655)) (node (lf 206716105818200) (lf 990900779202691086) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 3288473613) (lf 126452763689062) (lf 990899681972748336) (lf 3288473613)) (node (lf 797232803100295312) (lf 98962757828660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 1022431476971077688) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260711) (lf 936830091722735636) (lf 3260711) (lf 3260711))) (node (node (lf 5972959257) (lf 981896874993221660) (lf 999913479773749318) (lf 5972959257)) (node (lf 103916399648939) (lf 7896125300132025040954) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832795852) (lf 675616914080448524) (lf 14832795852) (lf 14832795852)) (node (lf 3277145) (lf 122055857520662) (lf 3277145) (lf 3277145))) (node (node (lf 88521290481808) (lf 7896044219945569435678) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 126452159529038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892973) (lf 1044949472155140108) (lf 892973) (lf 892973)) (node (lf 102263641554972) (lf 120960775290906) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1253521) (lf 918836587491065914) (lf 127554355183652) (lf 1253521)) (node (lf 97318390292621) (lf 810743594062610478) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 124805307432986) (lf 6510223377) (lf 6510223377)) (node (lf 16510730462) (lf 828743699054936084) (lf 16510730462) (lf 16510730462))) (node (node (lf 1543675923) (lf 837764092583575580) (lf 1044938479991488568) (lf 1543675923)) (node (lf 33538930286629) (lf 954862083492184116) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 127558584139844) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 127558248202260) (lf 3473717) (lf 3473717))) (node (node (lf 50031738740763) (lf 116556554731548) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570745373) (lf 8486466146488078221370) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 127552744275980) (lf 1859779) (lf 1859779)) (node (lf 3391845) (lf 828750296124751898) (lf 3391845) (lf 3391845))) (node (node (lf 99517413499043) (lf 86868130119710) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 981902374833176662) (lf 5973352521) (lf 5973352521)) (node (lf 16040911023) (lf 6493929531958414721038) (lf 16040911023) (lf 16040911023)) (node (lf 9060712476) (lf 7305658338692754096160) (lf 9060712476) (lf 9060712476)))))) (node (node (node (node (node (lf 286725) (lf 86865042718725) (lf 6789194540624220913696) (lf 286725)) (node (lf 810742502000967812) (lf 954849988864278558) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 117656066490454) (lf 14027399365) (lf 14027399365)) (node (lf 202317522370608) (lf 999881590177972238) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1646761) (lf 981886982274367546) (lf 999913477492047908) (lf 1646761)) (node (lf 97318390243469) (lf 837765192095285294) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027391120) (lf 124808529051674) (lf 14027391120) (lf 14027391120)) (node (lf 3547567) (lf 972858889278275604) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1035922479140667420) (lf 990899682509619256) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 98962758172724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 127558584156230) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522871) (lf 82467533045782) (lf 3522871) (lf 3522871))) (node (node (lf 33537319477275) (lf 117656066375708) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916332548268) (lf 102261293056058) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892455) (lf 720652910354235404) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 972865486348091418) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 86870345089054) (lf 7969840204539308245024) (lf 1204359)) (node (lf 1035923583015338118) (lf 783720896786710572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 1022407284762116108) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7969714093854136991758) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 963886877416013908) (lf 120957419634726) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 954858784151945262) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 124809469231136) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 6936714443421567451156) (lf 3178773) (lf 3178773))) (node (node (lf 7822230218758660702340) (lf 963869282075574300) (lf 999907981544439868) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 1035940071326974006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 15235530972) (lf 6510288981) (lf 6510288981)) (node (lf 3309887) (lf 999887088273063958) (lf 3309887) (lf 3309887))) (node (node (lf 34636696870935) (lf 783713200205316126) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 954875279510765644) (lf 1515681) (lf 1515681)) (node (lf 128108541313192) (lf 6789194529629104635916) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424627) (lf 936845484885409818) (lf 3424627) (lf 3424627)))) (node (node (node (lf 122887) (lf 95666437881902) (lf 7969930276531855818784) (lf 122887)) (node (lf 15637815465) (lf 94566321930284) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1022413881966198798) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 999895883829346318) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 117656804884566) (lf 7305757426680649449520) (lf 6420178585566483398790)) (node (lf 1071953480082866318) (lf 95664223289390) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134705007239381) (lf 1022424879364341808) (lf 134705007239381) (lf 134705007239381)) (node (lf 3178785) (lf 7674674278363839266836) (lf 3178785) (lf 3178785))) (node (node (lf 963857191877664902) (lf 102259816349724) (lf 127557845057598) (lf 963857191877664902)) (node (lf 11511025036863824265240) (lf 119853210615862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 6936642381429482881036) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457359) (lf 1044936278686498838) (lf 3457359) (lf 3457359))) (node (node (lf 53328528793629) (lf 86866653528094) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115941660810297348) (lf 117654455763022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 999902480764993548) (lf 1958115) (lf 1958115)) (node (lf 3473789) (lf 14764458010) (lf 3473789) (lf 3473789)))) (node (node (node (lf 598041) (lf 112159112134710) (lf 7674674287159932289060) (lf 598041)) (node (lf 12550758539) (lf 954857687324721196) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758518798) (lf 120956211978260) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1024123) (lf 990910674807488526) (lf 1024123) (lf 1024123))) (node (node (lf 9731956877) (lf 918821190502694940) (lf 1044949474571059248) (lf 9731956877)) (node (lf 3691405347) (lf 837768495059386420) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587207) (lf 127558584041528) (lf 48934106587207) (lf 48934106587207)) (node (lf 3440943) (lf 999907978860085268) (lf 3440943) (lf 3440943))) (node (node (lf 14563877015) (lf 116553870327836) (lf 127558114394182) (lf 14563877015)) (node (lf 12550815914) (lf 963872580610670650) (lf 12550815914) (lf 12550815914)) (node (lf 122610177982622) (lf 720652908340920332) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473755) (lf 990906277297782806) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 837756400431480862) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 981901273442500692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 127558248136716) (lf 7315497005) (lf 7315497005)) (node (lf 117656670355484) (lf 15571075098) (lf 117656670355484) (lf 117656670355484))))) (node (node (node (node (lf 548871) (lf 837756401169678366) (lf 7969786161343779700768) (lf 548871)) (node (lf 56628540137507) (lf 963857188119035934) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638077641) (lf 119855089713242) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 792711602964217870) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 1035930177802911802) (lf 122060555976740) (lf 1812045835)) (node (lf 103915460010125) (lf 981880382318624814) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 15571116058) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 6051252713483388846100) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 918829986595848220) (lf 999913478834225208) (lf 14161207443)) (node (lf 103915996995749) (lf 98964368818228) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 122059750137936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277113) (lf 120956345597974) (lf 3277113) (lf 3277113))) (node (node (lf 18143888187405) (lf 119855089664028) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307647519) (lf 102262903701562) (lf 34638307647519) (lf 34638307647519)) (node (lf 131407277777095) (lf 999887087601975308) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391851) (lf 828752495148040218) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 94566925910060) (lf 936836688792502304) (lf 1335443)) (node (lf 3825541159) (lf 7896017206044386557996) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1022420478901846028) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 7674584203072756809742) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112711552868493) (lf 116554675683335) (lf 999907980068044838) (lf 112711552868493)) (node (lf 34637770711055) (lf 1035923578652573742) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 1022424878559035428) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293461) (lf 990882087907393556) (lf 3293461) (lf 3293461))) (node (node (lf 47832446984211) (lf 1035926877187244060) (lf 990910677894496316) (lf 47832446984211)) (node (lf 31339772796967) (lf 119852807864374) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764505) (lf 639588114645499916) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195205) (lf 6936723451720333836310) (lf 3195205) (lf 3195205))) (node (node (lf 10551816850382935736334) (lf 783713203023888414) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13356277955) (lf 112156897706060) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 990888684440387596) (lf 893027) (lf 893027)) (node (lf 3408249) (lf 101159230963738) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1171591) (lf 95666438111278) (lf 990910676015448096) (lf 1171591)) (node (lf 3154485291) (lf 837764095133827116) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 1022431474152505358) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986798679) (lf 999902480899211278) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206178758790) (lf 119855693922394) (lf 999902483180912688) (lf 783713206178758790)) (node (lf 3288719405) (lf 1035923580129165358) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771093) (lf 936845487771353136) (lf 134704738771093) (lf 134704738771093)) (node (lf 3178789) (lf 1044936278552281108) (lf 3178789) (lf 3178789))) (node (node (lf 2214797335) (lf 102261024309276) (lf 1044943978355015748) (lf 2214797335)) (node (lf 33539064422427) (lf 126450683084854) (lf 33539064422427) (lf 33539064422427)) (node (lf 122060556427474) (lf 7674512144379207122956) (lf 122060556427474) (lf 122060556427474)) (node (lf 3490133) (lf 990895282181341206) (lf 3490133) (lf 3490133))) (node (node (lf 10625473221738958618640) (lf 86867861487646) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7822338331541218279556) (lf 119853479051342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859755) (lf 120955674804236) (lf 1859755) (lf 1859755)) (node (lf 86863432089607) (lf 120959567183898) (lf 86863432089607) (lf 86863432089607)))) (node (node (node (lf 1253511) (lf 119855693643830) (lf 7674692301558441803812) (lf 1253511)) (node (lf 26941055082509) (lf 963864886579478572) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1022405086409916438) (lf 53331750412361) (lf 53331750412361)) (node (lf 14020088513050675347516) (lf 6789077440436839301140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715085) (lf 86867861291036) (lf 127558114213936) (lf 10805715085)) (node (lf 12148170915) (lf 8486421107193269551156) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 124809335242812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178801) (lf 999913476418306068) (lf 3178801) (lf 3178801))) (node (node (lf 12416458905) (lf 6711525404) (lf 122060556337232) (lf 12416458905)) (node (lf 68723570860085) (lf 102262903521338) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556703776) (lf 846753699786342412) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375457) (lf 999917874599100438) (lf 3375457) (lf 3375457))) (node (node (lf 8338730055520019054755) (lf 918821191845249054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 1035944469373648980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909415) (lf 6936642382528994508814) (lf 909415) (lf 909415)) (node (lf 8926265372) (lf 738678303980027936) (lf 8926265372) (lf 8926265372))))) (node (node (node (node (lf 286739) (lf 954849991347306526) (lf 6936804522011184791584) (lf 286739)) (node (lf 88859811120682653817520134) (lf 981871588507598878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 8322318432) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 972855590743392270) (lf 679987) (lf 679987))) (node (node (lf 11476770955) (lf 117656670355534) (lf 999895885439959078) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 837765193437495342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1022418281220735008) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 6936696429023057936404) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 95663954444316) (lf 122060556140600) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 963872580610506806) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 127557308473424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440955) (lf 6493974572352735019030) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 8322318364) (lf 1302559) (lf 1302559)) (node (lf 1432179319744348190) (lf 112156629123148) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 128108608413863) (lf 7674584201973245181964) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408241) (lf 91263626166298) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106501) (lf 94566926286892) (lf 127554086748192) (lf 106501)) (node (lf 11342766245) (lf 837764092583657516) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849541) (lf 1022435872064864268) (lf 121509793849541) (lf 121509793849541)) (node (lf 958549) (lf 990883187016384526) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 1035944471454072916) (lf 990910676418101286) (lf 918828891648401540)) (node (lf 97318524510351) (lf 954858785225736238) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308436063486509076) (lf 124809335046180) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227927) (lf 999890386673778708) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546404981246148614) (lf 116553870131228) (lf 127558248529980) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 8322138166) (lf 31339772698647) (lf 31339772698647)) (node (lf 977398781112287384) (lf 639588117061419020) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162439) (lf 1044926383081701398) (lf 3162439) (lf 3162439))) (node (node (lf 122606218043535) (lf 810734799580200990) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 963886874261880910) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 7674674273965792755724) (lf 811083) (lf 811083)) (node (lf 3506553) (lf 103358254252058) (lf 3506553) (lf 3506553)))) (node (node (node (lf 139271) (lf 954862085975212084) (lf 127558114082848) (lf 139271)) (node (lf 11745468587) (lf 918828890305691692) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023639) (lf 120955809021966) (lf 2023639) (lf 2023639))) (node (node (lf 3288473615) (lf 9060712544) (lf 122057602351152) (lf 3288473615)) (node (lf 11879702701) (lf 954862082686631988) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 127558583975984) (lf 134704470204565) (lf 134704470204565)) (node (lf 3309861) (lf 990895282047123476) (lf 3309861) (lf 3309861))) (node (node (lf 3825410069) (lf 112155421147164) (lf 1044953873959813188) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 126452159529014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455565) (lf 1044916486805815308) (lf 121510733455565) (lf 121510733455565)) (node (lf 3473751) (lf 936831191234363414) (lf 3473751) (lf 3473751))) (node (node (lf 10625756950164750401552) (lf 7527109338470707314718) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 8322285646) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 1044943974596919308) (lf 893029) (lf 893029)) (node (lf 95666571690012) (lf 120960238354458) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1253509) (lf 8926494774) (lf 936838887815757860) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1035922479141093420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 124809334931478) (lf 6510223437) (lf 6510223437)) (node (lf 2023663) (lf 720657306387431444) (lf 2023663) (lf 2023663))) (node (node (lf 14027071633) (lf 783720896249823260) (lf 7969840217733447778360) (lf 14027071633)) (node (lf 837768498751226002) (lf 98962758025268) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 14764761150) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309873) (lf 1044953870738587668) (lf 3309873) (lf 3309873))) (node (node (lf 50029859676187) (lf 981901273039798300) (lf 127558114541656) (lf 50029859676187)) (node (lf 33538661785629) (lf 8043744288718243676218) (lf 33538661785629) (lf 33538661785629)) (node (lf 811075) (lf 972854491231764492) (lf 811075) (lf 811075)) (node (lf 3490145) (lf 738678302235164698) (lf 3490145) (lf 3490145))) (node (node (lf 88253503491431971867082756) (lf 963857187447881758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 1035944470850093140) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 675618011176157198) (lf 7449927727) (lf 7449927727)) (node (lf 9060515868) (lf 1044925284241145888) (lf 9060515868) (lf 9060515868))))) (node (node (node (node (lf 1204357) (lf 86870479077406) (lf 990893083829141536) (lf 1204357)) (node (lf 783718705347707014) (lf 1035914782559731742) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521091) (lf 1022398488668962828) (lf 6107521091) (lf 6107521091)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 909820592747806859) (lf 126452897726542) (lf 1044936279760240678) (lf 909820592747806859)) (node (lf 8707709974640019669132) (lf 918829986730311726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1022431475360464928) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 990879888884105236) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283283) (lf 98959670804508) (lf 972880879511126076) (lf 117110136283283)) (node (lf 103915996881045) (lf 954875276826345526) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 124809469689944) (lf 5973401685) (lf 5973401685)) (node (lf 3309885) (lf 7305631311597431685142) (lf 3309885) (lf 3309885))) (node (node (lf 18144022421519) (lf 8043555122140730982430) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548465) (lf 7896161338824648720460) (lf 1548465) (lf 1548465)) (node (lf 9076870068535266394278) (lf 747674508118507532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506545) (lf 127554489204762) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155205) (lf 95666571755566) (lf 1044942876427452448) (lf 1155205)) (node (lf 11879653541) (lf 963864884029079596) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 1022399588314824718) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 792711603903922190) (lf 8389566517) (lf 8389566517))) (node (node (lf 81604190059559036492267526) (lf 117656670437462) (lf 990893084902883376) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 963865986091106350) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 1022431475763118118) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162395) (lf 990888684977258516) (lf 3162395) (lf 3162395))) (node (node (lf 118208171532435) (lf 6711328796) (lf 122059749982270) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 981902372551442486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064394) (lf 6051198665889813790732) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3457357) (lf 1044931880639922198) (lf 3457357) (lf 3457357))) (node (node (lf 122056529404046) (lf 8486313008707584557086) (lf 122056529404046) (lf 122056529404046)) (node (lf 55531042054213) (lf 1035944469373550670) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 846753699920838668) (lf 1958125) (lf 1958125)) (node (lf 3375485) (lf 122058407641114) (lf 3375485) (lf 3375485)))) (node (node (node (lf 204817) (lf 98964972798004) (lf 990888686051000356) (lf 204817)) (node (lf 11745452195) (lf 94564711514156) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139599) (lf 1022420479438716948) (lf 44535523139599) (lf 44535523139599)) (node (lf 206716105818168) (lf 1044943974731137038) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 5435957261) (lf 783713199668314140) (lf 999906881227489328) (lf 5435957261)) (node (lf 1466419) (lf 98964368441396) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1022435875017654328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309863) (lf 120956211675156) (lf 3309863) (lf 3309863))) (node (node (lf 5973155865) (lf 112156629106716) (lf 1044949476047454278) (lf 5973155865)) (node (lf 103366643826858) (lf 8043699252721969889338) (lf 103366643826858) (lf 103366643826858)) (node (lf 14967070935) (lf 7674521151578461880332) (lf 14967070935) (lf 14967070935)) (node (lf 3342681) (lf 127553415659542) (lf 3342681) (lf 3342681))) (node (node (lf 2617548835) (lf 8043618172535514284062) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 8043744303011894837332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 990910674673270796) (lf 8389501029) (lf 8389501029)) (node (lf 112159112134684) (lf 122060286918682) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 1384593) (lf 102263507501114) (lf 990899681167441956) (lf 1384593)) (node (lf 103915460059301) (lf 6862999539014284247086) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027423944) (lf 124806381305882) (lf 14027423944) (lf 14027423944)) (node (lf 3162371) (lf 846758097832853524) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 94563234840604) (lf 936849882932035640) (lf 1812111379)) (node (lf 33538930286613) (lf 963869282746941492) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 124809335324742) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522869) (lf 720658405899059222) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 981902372551442460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658617006051033448476) (lf 963872583160873018) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1859747) (lf 6125039685380314759180) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 846764694902669338) (lf 3424613) (lf 3424613))) (node (node (lf 99517413531813) (lf 1035914782559551518) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 117654455844950) (lf 13490512069) (lf 13490512069)) (node (lf 1958063) (lf 675618013592076302) (lf 1958063) (lf 1958063)) (node (lf 774706000279355399) (lf 7969741125347505913888) (lf 774706000279355399) (lf 774706000279355399)))))) (node (node (node (node (node (lf 90119) (lf 86865042718727) (lf 6936768493214165762080) (lf 90119)) (node (lf 810742502202318980) (lf 954849989132714014) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270277) (lf 1035945570361720918) (lf 14564270277) (lf 14564270277)) (node (lf 1657385143260282928) (lf 1044917586451677198) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7379454317793767374980) (lf 981886982408585274) (lf 1044949473765752868) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 918829986595913774) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912656949392) (lf 124809065988122) (lf 114912656949392) (lf 114912656949392)) (node (lf 3383707) (lf 120956211380244) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 94566321848348) (lf 999906881764360248) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1035926877187604532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 120960238510160) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178809) (lf 891795194289274902) (lf 3178809) (lf 3178809))) (node (node (lf 15944730714125) (lf 119853210615836) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 1035930175722487866) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012121219142) (lf 7674566187574735667212) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 120957016735770) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204363) (lf 86870479306782) (lf 990895282852429856) (lf 1204363)) (node (lf 1384489) (lf 7895990184446622285868) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022408384273760268) (lf 14698504331) (lf 14698504331)) (node (lf 1859795) (lf 990879888481452046) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 981901275925528660) (lf 122056931262502) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 963865983540903982) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 127558583844896) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 738671706910261268) (lf 3195157) (lf 3195157))) (node (node (lf 954862087049461892) (lf 981883680853491740) (lf 990906279847919676) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 112158508154934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 14899970171) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 1044923084546768918) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870927) (lf 6862972508620426952734) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 8043744298613848326220) (lf 1450145) (lf 1450145)) (node (lf 128108541313192) (lf 6936768482219049484300) (lf 128108541313192) (lf 128108541313192)) (node (lf 3506547) (lf 972874282441244698) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 95663954444295) (lf 990906277968871456) (lf 188423)) (node (lf 15637881001) (lf 837764093925867564) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629957) (lf 1022418280012775438) (lf 130306960629957) (lf 130306960629957)) (node (lf 974951) (lf 1044936278149627918) (lf 974951) (lf 974951))) (node (node (lf 711647915559436422) (lf 119853210615813) (lf 7674692308155511570480) (lf 711647915559436422)) (node (lf 1071953480082833550) (lf 1035923578652721198) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510599237781) (lf 1022425978875985968) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211553) (lf 7969822183543728963604) (lf 3211553) (lf 3211553))) (node (node (lf 963857191810515078) (lf 954865381221548060) (lf 14899970110) (lf 963857191810515078)) (node (lf 101716906541208) (lf 119853479051318) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350219) (lf 666609714825691148) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490127) (lf 846759197478977558) (lf 3490127) (lf 3490127))) (node (node (lf 53328528793625) (lf 954849988058726430) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111478853827) (lf 1035945568885194830) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958091) (lf 1044938477038698508) (lf 1958091) (lf 1958091)) (node (lf 3506557) (lf 14898675738) (lf 3506557) (lf 3506557)))) (node (node (node (lf 598057) (lf 8926117942) (lf 990893084097576996) (lf 598057)) (node (lf 6862972516324592599178) (lf 963864884700430380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 124809334915092) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 999917874062229518) (lf 1007707) (lf 1007707))) (node (node (lf 10805715087) (lf 86866653331484) (lf 990910677089189936) (lf 10805715087)) (node (lf 3959840803) (lf 918833285265195060) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 1022425979681292348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457327) (lf 1044943975133790228) (lf 3457327) (lf 3457327))) (node (node (lf 10805780629) (lf 117653516173340) (lf 990910679236673616) (lf 10805780629)) (node (lf 1548349) (lf 102261024473146) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 747674506507796492) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 999913476552523798) (lf 3490139) (lf 3490139))) (node (node (lf 11476983971) (lf 918821190637289502) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 981901273710936148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 666610811921399822) (lf 15906480301) (lf 15906480301)) (node (lf 117656804573212) (lf 6493992592248802672672) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 155659) (lf 918821194328277022) (lf 990888685782564896) (lf 155659)) (node (lf 56628540203047) (lf 963857188387471390) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 119855089746010) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 846754799297970190) (lf 974931) (lf 974931))) (node (node (lf 1812062219) (lf 102263507877946) (lf 127558114115620) (lf 1812062219)) (node (lf 130304812884133) (lf 95663954509870) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933443) (lf 1022407286104293408) (lf 5704933443) (lf 5704933443)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681))) (node (node (lf 945853788350218387) (lf 95662746484764) (lf 1044949475107930168) (lf 945853788350218387)) (node (lf 103915996995733) (lf 1035926878664048692) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 124809469624400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309881) (lf 122055857225750) (lf 3309881) (lf 3309881))) (node (node (lf 33537319477269) (lf 6711672860) (lf 33537319477269) (lf 33537319477269)) (node (lf 1432179320012849198) (lf 1035930177198932026) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 131407277777063) (lf 1044923083875680268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457387) (lf 846766893925957658) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 837764097616855084) (lf 972865486348337184) (lf 1597587)) (node (lf 3288670245) (lf 810742497369554988) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 1022424876948422668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007157) (lf 1044925283033186318) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 116557293027412) (lf 990906278371524646) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 95665833754670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 936838889090973732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326229) (lf 999889287162134548) (lf 3326229) (lf 3326229))) (node (node (lf 47832447049751) (lf 98964368424988) (lf 999917877149237308) (lf 47832447049751)) (node (lf 31339772796951) (lf 6443089974) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374647496) (lf 5903597691702104670220) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973))) (node (node (lf 88521357582479) (lf 783713204902936606) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624713411) (lf 1035940071327137868) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 999895883695128588) (lf 893003) (lf 893003)) (node (lf 3424633) (lf 936849882931986458) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 98964972421172) (lf 999917875270189088) (lf 1237127)) (node (lf 3959791659) (lf 837764097012875308) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 124809334865934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 1044938477172916238) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 8926298208) (lf 1044938479454617648) (lf 1187857)) (node (lf 3288719401) (lf 837768490630168628) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 1022435874480783408) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195173) (lf 846758097967349780) (lf 3195173) (lf 3195173))) (node (node (lf 3825410071) (lf 102261292744732) (lf 999913479639531588) (lf 3825410071)) (node (lf 34638576050203) (lf 8322285622) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556427466) (lf 7969660049559096819724) (lf 122060556427466) (lf 122060556427466)) (node (lf 3359063) (lf 999902481436082198) (lf 3359063) (lf 3359063))) (node (node (lf 87046200935750735069642768) (lf 86868129923102) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 918844288368394372) (lf 119855089664078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 122055186432012) (lf 1663147) (lf 1663147)) (node (lf 94566925828124) (lf 122059078811674) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1384583) (lf 8926265398) (lf 990895283120865316) (lf 1384583)) (node (lf 33538393350157) (lf 981879283209945132) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465225) (lf 1022413882503069718) (lf 5436465225) (lf 5436465225)) (node (lf 1711436586065756220) (lf 7305586274501646270484) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11879456909) (lf 86868129726492) (lf 127558248431664) (lf 11879456909)) (node (lf 12148170899) (lf 918833288352202804) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 127558584074300) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211569) (lf 1044949472692011028) (lf 3211569) (lf 3211569))) (node (node (lf 14563942553) (lf 126450682937372) (lf 127558114476112) (lf 14563942553)) (node (lf 33539064438813) (lf 954865382027067450) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401054597152) (lf 76969974906892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408225) (lf 122060555862038) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 918821192113684510) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 116556554829908) (lf 1646665) (lf 1646665)) (node (lf 909391) (lf 666610814337318926) (lf 909391) (lf 909391)) (node (lf 6442680327) (lf 7231862355198526914592) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 548899) (lf 981871589245796382) (lf 828750296527601696) (lf 548899)) (node (lf 88859811120685952419553286) (lf 86868130267166) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214723) (lf 126452159529056) (lf 5302214723) (lf 5302214723)) (node (lf 111830139851395718072385586) (lf 120955808727054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624254603) (lf 117656804573262) (lf 1044931881713664038) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 837765194645454894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1022420480244023328) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 720657308400746516) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 95664222879772) (lf 127558114279480) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 102261024309302) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 120960775381080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473723) (lf 6789122477532624715798) (lf 3473723) (lf 3473723))) (node (node (lf 18144022454295) (lf 126452159528988) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685090993) (lf 112156897558604) (lf 12685090993) (lf 12685090993)) (node (lf 131407143297191) (lf 990882087370522636) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441009) (lf 972868784883023898) (lf 3441009) (lf 3441009)))) (node (node (node (lf 172037) (lf 94566926483500) (lf 7674728328156437577760) (lf 172037)) (node (lf 11879653543) (lf 918828887084285996) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 124809334849548) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 999890386271125518) (lf 958517) (lf 958517))) (node (node (lf 1171471) (lf 116557159039060) (lf 122060555993126) (lf 1171471)) (node (lf 97318524477583) (lf 954858786836348974) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237843) (lf 124809469263908) (lf 121510599237843) (lf 121510599237843)) (node (lf 3277079) (lf 1044926382947483668) (lf 3277079) (lf 3277079))) (node (node (lf 87421443301523) (lf 117653515976732) (lf 122059078811710) (lf 87421443301523)) (node (lf 34638307581975) (lf 116554675683382) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 990869992742436876) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211591) (lf 6936768487716607623190) (lf 3211591) (lf 3211591))) (node (node (lf 87971601760398) (lf 7896017198347805163550) (lf 87971601760398) (lf 87971601760398)) (node (lf 8338874188302428700867) (lf 981901273039798350) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 7969822179145682452492) (lf 811051) (lf 811051)) (node (lf 3539321) (lf 936852081955274778) (lf 3539321) (lf 3539321)))) (node (node (node (lf 204807) (lf 963869285229969460) (lf 127558248300576) (lf 204807)) (node (lf 11611234467) (lf 954857684640317484) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781975) (lf 122055320649742) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957263) (lf 126452763508836) (lf 127555160490032) (lf 5435957263)) (node (lf 11879686313) (lf 963869282075590708) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406084) (lf 1022420481854636088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162407) (lf 999902481301864468) (lf 3162407) (lf 3162407))) (node (node (lf 5972893717) (lf 954875276826345500) (lf 122060556238916) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 918836583800078394) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832845012) (lf 5903633720499123699724) (lf 14832845012) (lf 14832845012)) (node (lf 3490135) (lf 972859988790198294) (lf 3490135) (lf 3490135))) (node (node (lf 10805829785) (lf 837756397344473118) (lf 10805829785) (lf 10805829785)) (node (lf 56630151028807) (lf 126450683117646) (lf 56630151028807) (lf 56630151028807)) (node (lf 1024109) (lf 990906276626694156) (lf 1024109) (lf 1024109)) (node (lf 9060139036) (lf 122059749982234) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1384581) (lf 8321941511) (lf 120957285416996) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 94566322274348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448785) (lf 124809469149206) (lf 5436448785) (lf 5436448785)) (node (lf 2023647) (lf 747678904554307604) (lf 2023647) (lf 2023647))) (node (node (lf 14027202705) (lf 810742494416699420) (lf 990895284463042616) (lf 14027202705)) (node (lf 1482805) (lf 98964368638004) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 15235514430) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375413) (lf 122060555845652) (lf 3375413) (lf 3375413))) (node (node (lf 32437539397643) (lf 116554675683356) (lf 127558248759384) (lf 32437539397643)) (node (lf 68723570810925) (lf 963872581281824826) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 120955674509324) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 747685501624123418) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 981871586225799198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 981902372954128470) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119)) (node (lf 126452897726492) (lf 6789149504627947126816) (lf 126452897726492) (lf 126452897726492))))) (node (node (node (node (lf 1335429) (lf 86870344892446) (lf 1044936279357587488) (lf 1335429)) (node (lf 8486285992611741450374) (lf 86869740912670) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1022399588180606988) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 6936696425724523053070) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 8322138117) (lf 846767993571999782) (lf 1155085)) (node (lf 8707709976289488437388) (lf 7822338317239982850094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 972865487086747680) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 999887088138846228) (lf 3162383) (lf 3162383))) (node (node (lf 117110136316053) (lf 837768490630152220) (lf 120958896029756) (lf 117110136316053)) (node (lf 134702322458773) (lf 963882476215304246) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 122060287205464) (lf 6510288983) (lf 6510288983)) (node (lf 3162431) (lf 7674566193072293806102) (lf 3162431) (lf 3162431))) (node (node (lf 34636831121431) (lf 774706003769131038) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548449) (lf 8043735291414593568844) (lf 1548449) (lf 1548449)) (node (lf 9076870067985174806694) (lf 7969741114352389636108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539313) (lf 828759092217905178) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1220741) (lf 837765197128482862) (lf 990900780410650656) (lf 1220741)) (node (lf 12416524453) (lf 981879282806997036) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 124804099424270) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 7674638246268285353998) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370651179753903570950) (lf 117654187327495) (lf 1044936280431329328) (lf 81605370651179753903570950)) (node (lf 792729753094504590) (lf 981880382721572910) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 121510330785941) (lf 124809335062566) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195163) (lf 999895884231999508) (lf 3195163) (lf 3195163))) (node (node (lf 711652314142883974) (lf 126450682740764) (lf 127557308121150) (lf 711652314142883974)) (node (lf 1515577) (lf 117654187327542) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064346) (lf 6124985642184786214924) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3359055) (lf 6936804516513626652694) (lf 3359055) (lf 3359055))) (node (node (lf 999887088878010510) (lf 810734802667208734) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 55531042086981) (lf 116556554731598) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 7674692288364302270476) (lf 1941731) (lf 1941731)) (node (lf 3391869) (lf 127555965779994) (lf 3391869) (lf 3391869)))) (node (node (node (lf 335889) (lf 1035926879268028468) (lf 999895885305741348) (lf 335889)) (node (lf 12550791339) (lf 94566322126892) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1693418338862694456) (lf 990906276760911886) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3288604689) (lf 810734797835190300) (lf 999907980739133488) (lf 3288604689)) (node (lf 3691421747) (lf 837768491972378676) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 120958627897400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440941) (lf 122055723302932) (lf 3440941) (lf 3440941))) (node (node (lf 10268893333) (lf 112156897542172) (lf 990910678565584966) (lf 10268893333)) (node (lf 12617998514) (lf 918836585008037946) (lf 12617998514) (lf 12617998514)) (node (lf 122610245099679) (lf 7969669056758351577100) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359067) (lf 7969876227838769135638) (lf 3359067) (lf 3359067))) (node (node (lf 3422871587) (lf 837756398552432670) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 963886874932985940) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693613) (lf 999917873928011788) (lf 7315693613) (lf 7315693613)) (node (lf 8926117916) (lf 127557845057562) (lf 8926117916) (lf 8926117916)))) (node (node (node (lf 1646737) (lf 102263641718842) (lf 999906880422182948) (lf 1646737)) (node (lf 95119232770189) (lf 810743595673223214) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912656949392) (lf 124807186710554) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260675) (lf 81368021418004) (lf 3260675) (lf 3260675))) (node (node (lf 3422724115) (lf 963864884028997660) (lf 120958627594296) (lf 3422724115)) (node (lf 31339638464533) (lf 963869284625989684) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 122059079049286) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408183) (lf 747680004065935382) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957988797898440714) (lf 117654187327516) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685107381) (lf 981886979791339578) (lf 12685107381) (lf 12685107381)) (node (lf 13134604257418382426180) (lf 6493974566855176880140) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457381) (lf 87965091233818) (lf 3457381) (lf 3457381))) (node (node (lf 6641602578041397330052) (lf 86869740732446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 1035945568885276758) (lf 14027399367) (lf 14027399367)) (node (lf 7449747505) (lf 7674521152677973508110) (lf 7449747505) (lf 7449747505)) (node (lf 783713205641134110) (lf 990883188224344096) (lf 783713205641134110) (lf 783713205641134110)))))) (node (node (node (node (node (lf 155655) (lf 86870478733342) (lf 792721499508572192) (lf 155655)) (node (lf 1368103) (lf 8486457123895660675102) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 119853479100506) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 720654007852548110) (lf 958563) (lf 958563))) (node (node (lf 1138699) (lf 102263507648570) (lf 990910676283883556) (lf 1138699)) (node (lf 103915728511117) (lf 95662746550318) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 14764761114) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 122055723008020) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 95661135872028) (lf 999907981276004408) (lf 14161191059)) (node (lf 101716973740197) (lf 98964368785460) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 124809335406672) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211577) (lf 936831191234068502) (lf 3211577) (lf 3211577))) (node (node (lf 33537051025429) (lf 119853479051292) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148511) (lf 102262903668794) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400242012121219110) (lf 7969714092754625363980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539303) (lf 122056528363546) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335435) (lf 783720902088310828) (lf 999902482107170848) (lf 1335435)) (node (lf 2751782949) (lf 6862999537914772619308) (lf 2751782949) (lf 2751782949)) (node (lf 981896882577490058) (lf 1022413881831981068) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 999887087736193038) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787531) (lf 116554675683333) (lf 127554489401382) (lf 112709673787531)) (node (lf 34637904994319) (lf 981880382318821422) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 1022418281489170468) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 7231862348601457147924) (lf 3227925) (lf 3227925))) (node (node (lf 954862087250813060) (lf 98962489376796) (lf 999913479102660668) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 116553870327862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 15571116252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 7674584207470803320854) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 783713201815928862) (lf 34636696838159) (lf 34636696838159)) (node (lf 103366442483872) (lf 963882476886474828) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108541313192) (lf 7674638245168773726220) (lf 128108541313192) (lf 128108541313192)) (node (lf 3252619) (lf 120958090608666) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 95666437914670) (lf 999913477223612448) (lf 319495)) (node (lf 8560118009301034123428) (lf 7896044227642150830124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 124804099719182) (lf 121509793800333) (lf 121509793800333)) (node (lf 974935) (lf 846754799432466446) (lf 974935) (lf 974935))) (node (node (lf 783705509597364358) (lf 119855693693018) (lf 7969840213335401267248) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 95665833902126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 936845486160740400) (lf 134704738771141) (lf 134704738771141)) (node (lf 3244321) (lf 990893083023835156) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 963872580610506780) (lf 15571058750) (lf 1253401)) (node (lf 1531963) (lf 119855089664054) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 7231790286609372577804) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391829) (lf 7674692293861860409366) (lf 3391829) (lf 3391829))) (node (node (lf 53328528793617) (lf 963857187447685150) (lf 53328528793617) (lf 53328528793617)) (node (lf 117111747289283) (lf 117656066375758) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958059) (lf 936825693676224524) (lf 1958059) (lf 1958059)) (node (lf 3539325) (lf 15569764378) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869320014184452) (lf 5234933767) (lf 1044936279626022948) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 963864884968865836) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 127558583746580) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 122060555796494) (lf 1007675) (lf 1007675))) (node (node (lf 11879456911) (lf 963857187447488540) (lf 999917876343930928) (lf 11879456911)) (node (lf 3959840787) (lf 7896125296833490157620) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 1022431477239513148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3506479) (lf 7969930269934786052116) (lf 3506479) (lf 3506479))) (node (node (lf 12416393365) (lf 119852807864348) (lf 999917878491414608) (lf 12416393365)) (node (lf 33539064504365) (lf 102261292908602) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769360) (lf 792710503452590092) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539291) (lf 1044949472826228758) (lf 3539291) (lf 3539291))) (node (node (lf 12013854883) (lf 7822338308443889827870) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 981901275321548884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906472108) (lf 5903624714399380570126) (lf 15906472108) (lf 15906472108)) (node (lf 119855693643804) (lf 6789140497428692369440) (lf 119855693643804) (lf 119855693643804))))) (node (node (node (node (lf 286731) (lf 86870344712222) (lf 999895885037305888) (lf 286731)) (node (lf 88858040197222780681601030) (lf 963857189998084126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1035947769384976474) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 78069486534670) (lf 974899) (lf 974899))) (node (node (lf 5033385995) (lf 112159112298572) (lf 6936768496512700645414) (lf 5033385995)) (node (lf 130303739076749) (lf 95664222945326) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 1022408385615937568) (lf 5704933395) (lf 5704933395)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 963865983540641820) (lf 990910677626060856) (lf 1220629)) (node (lf 99517816152213) (lf 918836583665713206) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 127557308276816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359035) (lf 127553415364630) (lf 3359035) (lf 3359035))) (node (node (lf 33537319477261) (lf 126450683084828) (lf 33537319477261) (lf 33537319477261)) (node (lf 1432179320012849182) (lf 954875276826361932) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 135805324288199) (lf 6936714439023520940044) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 120957285203994) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 954857687928700972) (lf 120957016981536) (lf 1597603)) (node (lf 3825541157) (lf 8486313016404165951532) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 1022425976460066828) (lf 121510062301387) (lf 121510062301387)) (node (lf 1024117) (lf 6936723447322287325198) (lf 1024117) (lf 1024117))) (node (node (lf 918813498284261508) (lf 116557158842452) (lf 999913477626265638) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 7896161322331974303790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623812) (lf 1022431475628900388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162391) (lf 1044925283435839508) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 102258474139676) (lf 122060556173372) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 6711525430) (lf 34638441930791) (lf 34638441930791)) (node (lf 977398781112287384) (lf 6124958620587021942796) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260741) (lf 7674593214670058078230) (lf 3260741) (lf 3260741))) (node (node (lf 122606352326807) (lf 810734797969588254) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161584323) (lf 112158508318796) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 1044931879968833548) (lf 892971) (lf 892971)) (node (lf 3449251) (lf 120958627545114) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 837768495663366196) (lf 1044953871543894048) (lf 1368199)) (node (lf 3959808043) (lf 7896125292435443646508) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 127558583697422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 936826793187852302) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973581) (lf 9060515936) (lf 936845484885524528) (lf 1140973581)) (node (lf 3288702993) (lf 918833285130797108) (lf 3288702993) (lf 3288702993)) (node (lf 121510330671253) (lf 124809335144496) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227941) (lf 7674692292762348781588) (lf 3227941) (lf 3227941))) (node (node (lf 5972893719) (lf 1035930175722176540) (lf 1044949475913236548) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 126450683117622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120960977617098) (lf 990873291277369356) (lf 120960977617098) (lf 120960977617098)) (node (lf 3408215) (lf 1044938477709787158) (lf 3408215) (lf 3408215))) (node (node (lf 10625756950164884652056) (lf 1035914782559354910) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 954873085387358340) (lf 6711672910) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071986468854513834) (lf 990899679556829196) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 94567060045852) (lf 127556636950554) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 1646727) (lf 8926298166) (lf 999902482375606308) (lf 1646727)) (node (lf 33538124849165) (lf 981879285088993324) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223439) (lf 1022425977131155478) (lf 6510223439) (lf 6510223439)) (node (lf 1711436586065690684) (lf 7674521155976508391444) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14026940557) (lf 1035914782559158300) (lf 846777889176649784) (lf 14026940557)) (node (lf 12550824099) (lf 963869282075787316) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 124808529051710) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244337) (lf 990910675210141716) (lf 3244337) (lf 3244337))) (node (node (lf 14564139161) (lf 8322138140) (lf 127558248693840) (lf 14564139161)) (node (lf 68723570860077) (lf 954865382295502906) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 891789696731136012) (lf 827491) (lf 827491)) (node (lf 3440993) (lf 127558114000918) (lf 3440993) (lf 3440993))) (node (node (lf 55528894308389) (lf 918821193724297246) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 1035944469373681748) (lf 4899528773) (lf 4899528773)) (node (lf 909359) (lf 7674512145478718750734) (lf 909359) (lf 909359)) (node (lf 9060483100) (lf 7674584212968361459744) (lf 9060483100) (lf 9060483100))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870344859678) (lf 7674674284960909033504) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1035914782559698974) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 126452159529060) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 122055320354830) (lf 2023669) (lf 2023669))) (node (node (lf 11476787339) (lf 8926265422) (lf 6936804525309719674918) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 8486340039101441851438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 124805307678752) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 83418980840614172431630340) (lf 1035923578652311580) (lf 127558248497208) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 102262903357494) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 124809335472216) (lf 1777753) (lf 1777753)) (node (lf 3506491) (lf 6936696430122569564182) (lf 3506491) (lf 3506491))) (node (node (lf 18144022454287) (lf 6641602572536254922782) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685090977) (lf 1035940071326990412) (lf 12685090977) (lf 12685090977)) (node (lf 135805189808295) (lf 999889286625263628) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457393) (lf 120957419438106) (lf 3457393) (lf 3457393)))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 7969876233336327274528) (lf 303109)) (node (lf 12416524455) (lf 94563234922540) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 124809469067276) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566565) (lf 1044926382544830478) (lf 8389566565) (lf 8389566565))) (node (node (lf 43432789811215) (lf 981902375437156438) (lf 6936804530807277813808) (lf 43432789811215)) (node (lf 131403519221903) (lf 963865984212058158) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530437) (lf 127558583877668) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 6936768486617095995412) (lf 3293463) (lf 3293463))) (node (node (lf 118207768879251) (lf 119852807667740) (lf 972891874627551294) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 116554944118838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311240331416) (lf 666609712409772044) (lf 119311240331416) (lf 119311240331416)) (node (lf 3227975) (lf 792716001950433302) (lf 3227975) (lf 3227975))) (node (node (lf 999887088878010510) (lf 810734800788160542) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1613893) (lf 116554675683406) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 990893082486964236) (lf 614443) (lf 614443)) (node (lf 3187075) (lf 972880879511109658) (lf 3187075) (lf 3187075)))) (node (node (node (lf 335879) (lf 981883683739484212) (lf 6936768495413189017636) (lf 335879)) (node (lf 12550774955) (lf 963864884029276204) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1022413882368851988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852466233) (lf 127552878788622) (lf 7852466233) (lf 7852466233))) (node (node (lf 2214731789) (lf 8926494820) (lf 7969876242132420296752) (lf 2214731789)) (node (lf 11879686289) (lf 98962489393204) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 1022425979412856888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227943) (lf 1044938477575569428) (lf 3227943) (lf 3227943))) (node (node (lf 3825475609) (lf 963882476215304220) (lf 127558114377796) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 7822338323837052616762) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832845004) (lf 6124994649384040972300) (lf 14832845004) (lf 14832845004)) (node (lf 3227993) (lf 120956345892886) (lf 3227993) (lf 3227993))) (node (node (lf 10805829777) (lf 7822257243650597011486) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 8322318414) (lf 56630687948871) (lf 56630687948871)) (node (lf 893005) (lf 999913475881435148) (lf 893005) (lf 893005)) (node (lf 102263507337244) (lf 127557308121114) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1646725) (lf 9060712502) (lf 122056797044772) (lf 1646725)) (node (lf 97318390292645) (lf 94566322307116) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 127558583762966) (lf 6510223433) (lf 6510223433)) (node (lf 1958111) (lf 792714901499101204) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 94561624227868) (lf 999902483717783608) (lf 1204243)) (node (lf 31339638579237) (lf 7896161325630509187124) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 15571116094) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424565) (lf 127558113984532) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 116554944118812) (lf 15571075292) (lf 50031738724379)) (node (lf 68723570810909) (lf 963872581550260282) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 122055186137100) (lf 1892579) (lf 1892579)) (node (lf 3375461) (lf 792721498568917018) (lf 3375461) (lf 3375461))) (node (node (lf 99517145063587) (lf 86867861684254) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286981) (lf 981902373222563926) (lf 5973286981) (lf 5973286981)) (node (lf 1958119) (lf 6124994650483552600078) (lf 1958119) (lf 1958119)) (node (lf 8926494748) (lf 747685503234785312) (lf 8926494748) (lf 8926494748))))) (node (node (node (node (lf 1597573) (lf 86868129726471) (lf 846764695037116448) (lf 1597573)) (node (lf 1035920284480454790) (lf 1035914784036143134) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 124803965206540) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 720654009865863182) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 8926494798) (lf 990895283255083046) (lf 42334217805837)) (node (lf 1433647) (lf 7896125293534955274286) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1022435873407041568) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 1044923084412551188) (lf 3244303) (lf 3244303))) (node (node (lf 810731505810817156) (lf 918833285130780700) (lf 122058407657532) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 981896874993221686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 127558584303704) (lf 5973401673) (lf 5973401673)) (node (lf 3244351) (lf 7969714098252183502870) (lf 3244351) (lf 3244351))) (node (node (lf 34636831121423) (lf 774706005648179230) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416589985) (lf 954875277631717452) (lf 12416589985) (lf 12416589985)) (node (lf 15638249672) (lf 990883186882166796) (lf 15638249672) (lf 15638249672)) (node (lf 3359091) (lf 846773490995822618) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1351813) (lf 95666437734446) (lf 999907979665391648) (lf 1351813)) (node (lf 15637749925) (lf 94564442882092) (lf 15637749925) (lf 15637749925)) (node (lf 130306960662733) (lf 1022405085873045518) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852433461) (lf 7969786151448175050766) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938927759) (lf 117656670470230) (lf 846773491130138672) (lf 96217938927759)) (node (lf 1071953480082866342) (lf 8486484154289517969454) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 117112149942421) (lf 127558583894054) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 1044931880505704468) (lf 3277083) (lf 3277083))) (node (node (lf 7895918115861830975622) (lf 8321941532) (lf 120960775290942) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 1035945568885194806) (lf 3825655861) (lf 3825655861)) (node (lf 1558312547386998810) (lf 6493920523659648335884) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3408207) (lf 7674674279463350894614) (lf 3408207) (lf 3408207))) (node (node (lf 122056462221454) (lf 837756396002263070) (lf 122056462221454) (lf 122056462221454)) (node (lf 97926090784102505085681668) (lf 981902372551442510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 7969840193544191967244) (lf 1941707) (lf 1941707)) (node (lf 3416479) (lf 114354578505754) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 98964972994612) (lf 1044931881579446308) (lf 598033)) (node (lf 11745452171) (lf 954857685445673004) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551622) (lf 1022425976996937748) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1693418338862694456) (lf 999913476015652878) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5436088337) (lf 86865042718748) (lf 990906279042613296) (lf 5436088337)) (node (lf 3959857203) (lf 8043618184630142189620) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 124809335210040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522861) (lf 127553281441812) (lf 3522861) (lf 3522861))) (node (node (lf 10805780631) (lf 1035940071326973980) (lf 999917877820325958) (lf 10805780631)) (node (lf 12617998506) (lf 918836586887086138) (lf 12617998506) (lf 12617998506)) (node (lf 14967070879) (lf 990874390789013516) (lf 14967070879) (lf 14967070879)) (node (lf 3391835) (lf 999907978994302998) (lf 3391835) (lf 3391835))) (node (node (lf 11208532131) (lf 837756398820868126) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 963886875201421396) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501005) (lf 122060555780108) (lf 8389501005) (lf 8389501005)) (node (lf 9060335644) (lf 14899970074) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1384601) (lf 954865384510095418) (lf 999907979933827108) (lf 1384601)) (node (lf 103915460059277) (lf 810743596881182766) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912656949392) (lf 6644285466) (lf 114912656949392) (lf 114912656949392)) (node (lf 3416479) (lf 891794094777647124) (lf 3416479) (lf 3416479))) (node (node (lf 5570207763) (lf 981879282806915100) (lf 122058139222072) (lf 5570207763)) (node (lf 33538661720085) (lf 981883681256456244) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 124809469542470) (lf 122609976631447) (lf 122609976631447)) (node (lf 3424567) (lf 792716001010728982) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 117654455762972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 981886980059775034) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 6789122472035066576908) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359079) (lf 891800691847462938) (lf 3359079) (lf 3359079))) (node (node (lf 774711505958748292) (lf 7896161313535881281566) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 117656066457686) (lf 14564270279) (lf 14564270279)) (node (lf 7315529777) (lf 7969669057857863204878) (lf 7315529777) (lf 7315529777)) (node (lf 810734803271188510) (lf 999890387479085088) (lf 810734803271188510) (lf 810734803271188510)))))))
set_option maxRecDepth 524288 in
private def p33151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa0a0c04d028105160268144828701340a140c980960322061c04b0185031602580c4816700ec0594123807a048a09ec04d0279049e01e81268b3715dc2cd45998aee16620fec03f03f9081601f8204840300fc1004203807e080a1e6c04107990f2e02083ca87a301041e843cf80820f3a8c6c663231949d633192748f13013c3c4467b8cf6005a943c0c3012e4a1604c85ce9aab355473481851df54a0e2e5826304c218ac940c49f094200c293fc5cb0b92026c8fd527da11e42dc1998f34a4f70ec41f252798132031293bc04b009e0b0293ac6650cce2e02138c5dd03e209c2939c57b0b96080414b52718ade15c460b526f8822119c230526d9b963b6c0c5902ea4d70ffc20283b4a4d305fc0c58d74a4cf3bd40c58ddea4cb395489d845d2269498e7038d2d030a379a387c6630e1d49864158827070a20b2913c5710be6193493047bda44e1ef2930c20d0b0d1b8e37182aca4bf18dc2ed866b8cc619aa92ecd811cf5469620b917ea313061463c4f759eee3a3c0c28d7c8cdb198c3364e8d849e46226bdcf751af6061474647438f321d0a6c0cd6b1b0206147bd4d6b82fe062c6b5470fa34a1c3a92dc207057d4966179862aa4af199c1278385069d1df618086f98efa1e6437c519fa33e185292ac227197d494e2e382968ebb1d743e4876b0acd1e0e3c187af0e8149463cc877c8d171e9c34580668d9f019c36781f2a49f1dec3d787c08d5f1edc35747a18f7e1e8430a523d839a48f435946a58f721a92926c6c703a5492e07c8130a493058c09e524785be0b8456d46ff8f5e1bfa922c63d0f471ebc3d186148eaf1e9c3ab52438d861a763db869ca483073491fc757247b1e9c36348cf8f0a1c523a9c64b09ce1d4c2c246938f721a4a414c36f06d620a23acc8cd119e0212367c6cd0d111a36033868d0eb119a63d386ce89bf45fc31c85ad0cd1135e26b861b09bd48ee0e1856aa4730bc417791fe8e331c643938766a44315ac240c4810eb91e2e32792208ea31ebc3a845b98bda11a42dc878b08bd1d163ba8744a46f03d404252358e4e1c62919c2d3057d48c616982c28f0b1e643c2522f8cce0b841c3834ea45b1db42b4522ba3321eea914c66702f214fa913c7bf0ed947f62fd85cf084a108c8fe83628e7b1eec3e4873c8b1315c42c4522581ce03128fec2ef23f9488e2e486250a9d4886096833aa43f0f5c2c2521d880e021290dc41f092e154c2a7517da2f60d848be82ef05e2480a90cc4910a751aee3db86baa42f1b2490ac68d00cd45ee2e6826104c645ea384c7a70e111e2e3c587bf0e7d1c363b4870ca427124427452118b2616923c6c78d0b71480631482ef05e248042a8467f8cfe1ef2907c4690c09483612e835ea41709742e7520984ba17ec33c862306c5481e30e862909b10d6e12e85fb06b6188c33c52058f921d723b9c07d01020762340c76d0ad514c634087728a5b14b404085308a27126424d80308a1b144c310850c8f1315dc2bd821c8d0b1a143c485b88ce319c42dc87bb0f921e223b2c6810ec91d7e3df875ea4071094900c423006147fe210841d006147f61788030a3f715e42bd80308abb12742ae85508e771e6439d51f98c0647ce3de87bf0f251b862ec91f30c061b843e48790a37317948dc51f783ce088a374c25d05851a0e34186e88dc71b8c8fac7af0f0547ce12582cb0559460e8c185b88b130f5c2c447538f0a1e643a951f18b721d8c3cc878c854316bc2db8605054211828f7c24f05c20d5a8f6c5d523d7198c33451e98eba1f243dd46e58f321b928f3c0cb0192009403c813ea3cb086c2fc821ea3c7013c10d85f9073d1a363c7868ca3c30eac1f24329807e08cc0ef8200863f0c7c30e8328815b00ec14380ac839f054407d8113039e477e35287b90d89477624e854aa3b7035c0e551d9820e041431551d7800a001c0bd51d585d20d6a8e9c3fd08fd474631186290a15473e27684f30c55473680882312039472e01e8167010946c62c98401236116562bb85950b9d47260ef81fea38f0c7c11f85a4a38b0c8c32083cea37b01448de51c3809e094c12a821ca38340ec1fa9048a37f32641f88c9aa37b0ec41f151bb83ca09928dcc2570b9d46de80082271fe546c602791b0a36b013c11b8084a36708c41a1473384a6179420f85ce800308b4007800104d207cc39982d0a363087c01783e689fb140c27e862aa35f0ff424151ad80a2100404251ab8aee194431551a9a34e02bc2f28294a34f00ec05647338dda1b363dc86cc873f08cc3994397873e0e5c85f4733809e077c10f47118f6e1cca0d5c35703561b0638887bf0d81469634287bb0ce1468e331870f0e2e1a1434087bb0eca14f429f86090b5a19c20d4c389017206a28d0d1a10ce21eec342870f0f3e0d3c2da8614a34316ac2d78615069e467e3d187af0e2546760818124a33701e429751998f921c3a240c7c90ed511ee23d807d090110b62338411085945e68bc8550a32f095c1bf835e8b0315bc31e85dd0b0146561748326a32714642b351918d661e9c34f518f82f20d5a8c6c63b0bc20dd4335518b8f7e1c428c4c2df069d16060f88580a30f101c2d3518582f2093c29e861306ad460e3df878aa3030b841aa517f8cca122c29d517d8a9e18a41b0517b8a9e45e625184a50061168620883d708bd167e2cf80830b41) (ReplayFast.packedGroup 6 0x23405e539b81be035470d50d787f20fd486b5399806a00e401b8ea6842b08a410a539787f23442872d00d21ca159486f5395a502143a8c2c3fb23094e4e0ed81f2a7230a0c0ff538f98ce0bfc65b538d86f24e2e2f0866ea71305a4093538784ae0d7a9c2c51902221224258538382be050a9c0c0e50191387e0d08e1ea6ff1bdc181537d8c5e19b29bdc63925414de628c8568a6ef1a5c354537584ba0d8a9b9c2dd06714dc612582aea6df1904315536d881a16a29b5c1f126d318f42bf536785ba1e8a9b2c36b0f314d8e1bf92f4a6c318e4336535f8c8a1e8a9aec389049e1e929adc389049e1d9c91a87a4a66b4cd41aa53598b5e19aa9abc25305854d5612985cea6a705e41aa430183e20c029a8c48b0a794a0e174928323a94d3e32a862aa69b16cc29d534b812200c29a4c5fb0cf14d1e2f091eaa68b18bc8f552c78c764b1a9a1c12d2683146c274533f82ba04f299ec6550b354cee2b8864d0f454ce6174835ca66f0e6c16153358b6e14fa999c26306bd4cc61c382e102f20d5c2db9228a65f0974972532d86ee4cae31d866ca65309341b7922e855f02e42fa82aea64f06540cc8f54a64b0514084835ca6471a3c3dd432d89d20cb432e5217a42e072a990c68b0d3d1e2e170878aa63f020c03f8536a5631924958526f817217d4937531d8c5e4a5a98dc5cd05314c6620b80b90bea118298bc38705c20d4298ac16302854c4e0758450a62308dc110530f80f601fc0ec530d82d6076403d8344a6170fec1e65309892a1362983c3c709a94c1629887b2a60701e4242530182e20d4297fc2e906454ace9598678a5fb0a342e752fb82be04f297cc6a50d0d4bde03c8536a5eb095c1b052f385d218aa978c5db0c6e47aa977c09701954bb612b92e4a5d709841318512a5d3024c8d352e783f20a52972c37d23a94b8e1d783caa5c319fc8f552df8bf2166296ec1e303f94b6e2f385cea5b30eac1f152d7a52e119c90fd21f0f894b56335922b06a14b4e3aa8614a57718bc323851b22fe4aec3b052d18bee19441ff840d0b314b3e2fb86510b3a166411c85a8a59b04f401280caa59708e410d52c98f8a47aa963c3770cd54b1631c929680cf0efc3928066a58718c42be52c18f4e4afe32c92bd8e9a1ea295dc75b0cb14ae633f87aaa56f00b41f252b58c62196a916d29f24594ace2e3835ea56318bc291929f0f561972957c2c3058a096c10f44e789ce1d443b052ad8de61a22955c167023d4aa612e8360a54f0b7c1a852a5a3b2047a951d1e90cd54a862f0866aa537070c0b9929aa53f1d7c33f84dea53b1abc33e45498aa6125c2a4529b8a7a4a662408568a52f177c8f545a188ce168294ac62f0bbe4864949d1e923d54a4607480c8a3df105c8f7917ea51f1d0c3b1528d8a46159a945c0f303b14a1e0cb856aa49713c429a521f8a62159a90cc49123fb104c29d51ef8ec61d0c23046718cc6093c1b88670a3cf08ec10251c9882e14ea8e2c2d705aa02128d4c6330a4619628d0c51d0cb11d063a0875109cd463e07380c8a30b0eac1f351818a361962746c41322fd35ae12e91fc8b7310442dc42a18bea0a823e4c041238906ae33381aa8f7f0e248c247b98cc646823dbc04b250d1d4e2b8875289bf198c26f46e185961b820e7c17f039d1ebe01f91c88f5b00ec8d447a78c96487a3d2c667231d16862f885a08f3f06346b547998cce3a323cbc04524951e3e33292188f1b01348f3477f870a47ba1a9c66706a515f62b7857c822700d408945858ae216120fac03703e907ce01b81f2878300e41e043bf80720efa1e1c0390785029601980a4814300cc05040a38066028a099c045026504c60228130825f01140974117806a045a05dc043017502f602180bc8423011c1084213808e084a107c047041d046601a8118842b011c10a4115806a04523bcc66723010f6e02483da87b301241ec47478f7e1d1a3bac7bf0ef11a3e3e4868e8e9b1f243bf47378f921d3200bc78f002d1cbe3c7872e8db31e3c36c46d18f1e1b4234bc78f0d2d1bc63c786f08e5b1e9c39646d78f4e1b5a359c7a70d651a9e3d386a68e4f1e9c39b47038e4e1c0a37dc7270df51b7e39386de8eab1dd43aa474b8eea1d2a3bdc7990f191da63cc87968eb71ebc3d646f78f5e1bda3a4c7af0e911cc63d7877a8e4b1c9439847398e4a1d6a395c7250e711c8e3b487228e371da438d46f38ed21bca36dc7690db51b4e3b486d28e3b1ee439546bd8f721af233dc7b70cf51b563db871c8d231edc36a46158f4a1852347c79f0c29019e34880668d131a3c03346878d12019a33ec68700cd005e33e80168b0f15c42c3434f8cce0d3a1abc66706ad0d46333835086ab199c1aa466f8cc619ba29fc6650a7d14ee332853a8a7b199429e45418cca15022bfc56f0afd49ee028927aa4f3012c93c526b8af249aa924c04d249148960259224a3ef013c8fb51e38466478a8f2c04f23c902b607680aca3c301448f05289846647228d8c2392361086e027821a843b013c10e421f809e087a111c04f04450f9e02883e687d701441f543e580a20f921f1c05107c50fa602883e88443013c11041ff807e07fa058c03b016102be01d80ae83d715ec0f543b58af20ed2092c03d0249048601e8120823f00f408f40c78096031a065c04b019516762bb859ca33b00f48ce413f809a)) (q (ReplayFast.packedGroup 6 0x11040574cab807200dc65546cf83b61b3aa6ed4dd031a060c62854dd98b605fc63e54db81ae037c61853c98d4a4f22a6cc4cf088e0f42a6bc44108f5317601a803918b95336a668c2b0316316aa66c18d299953560108069015d534e18a94bea9a3011c0218c40a99f024406354cd831e306aa65d4410c05532668885651a3d531e6698229197d52b60238cbe9a370ffca564d0d9a1a159468d54c58ef61c541aa54c382ca049aa44c15d2911530634e80ba8d871b0c357812ea97f15eca4b54bd804a02baa5dc14b026131be024804518dd52e630f86250aee15e41f28510a96f15dc2bd821ea96b16dc2a054b382ee52c6248853ca95f15e426083cea95b15dc2bc84f107cd52ae21c8403079952a61998c6aa94f32dc63382fd19c552962b094a388124ee2a50c167024d121620180ef087a1212a4fcca1186a0604644549d843e0afa9f9c0ef27e552163459484a55b4ab4168549b86520afaa4cc6910cf9525e11e820099ff324c64682fd18a531d667f8d1b09ca31d2a4ac4c52711524e20b853ea92303d4241521188024842346c68d0a4d523e344870d236552362dd85c10585522e0f382f2a78f058c9e354898206047a908c2392421521e2cb821ea90b1b1c0e85483846e087aa40c10328ff05740a0547d83be07f2a3dc0ed234d51e6155908e9f1b0804194823f0b353a8e2ce92cb0b312a6e239846f1535363e7c68d8f030a3a8aa3bc5e5053551d66e1906f04d6432a989c0f3262551ce026804b037d48069009471a8e20d8a900c629240151c62e6826104c645e2a37c4910a81519e2bb865526dd518e26d844709b148b6291922ca6df12549b7544b892251923d3c5710f4d45ee0af813e91e718a48bd47d191e6512c488849d121e188431487d10fa6518c8bdc54322f60d8aa31c91527f6245c486864b28c6244aa32d1eb23d24722a25d44b12311206240928ca89723cc24389150baa47ac3dd920523922432479c91511e62444a25890f092224642ea946728c951b6323851d28d747aca34d2b90cb1519e4798911082e2432a32d1eb23d214eaa25c8f312222454a2585611226243446d8919250f11bc20b85ed0baa47ac3e187bb0f8a1d0c902853108c24a1c29f52c98eca175496454618eb6517e2c2865907a6145c285544ba896245c2f5890d122a246448985d508de514aa25c65327f550de015821a91e750dc47951378ab619e2479d44b28be5184489890d08de17b448789150a3a4b0448b8577226e11ec20f91b911e6176432c94410c0144de489890f0a3a2434237855f11b6519489b94670ada24643b6867f2689519e0cc8fd0a8cb244c487851d122a14b448c92d72436242aa31c51d2581518633b945f921a244ca25890f0a3a2454960891728bb19449fd52c18bda15c4960545b82c2050aa27c74d0f75512ea27855b28961542a2cc7c328af1da4300545580f204f2a29c60128a347cc8f5544f8ab61f443e992018aa21094900544d893a142a926c68b2499512e2e68362a893107c2ae47758eea15fa376c0d905a2028434986eca88f1dd432c54458cb24af42c244ab8dee1d6c3d1830309561972a21c65b28831d6c3ca543f85ba1a3aa1ec74308bd50ee8e487650f8a19ba48ac631122950e6126834ea86f19244835435852a0a6c16b80aea8670f1c1da54318c460c82a17c57f0eea196a9a2c5d526891dd63ba87aa8f3b1b7c3ce542d853a0a640fc8259006150ae1b8866ea85318ec1b5866aa72b18e48f54703a44e08343c38703067504de0158025026e4e52a0ad1d92829509e0a0872b8216042431546a18e561a82393c0d501461a54393845d07b150962fc82bea84712b407c8116a84316ec2e2845088af115c2df844ea83f112c21b85cea83b0bbc1308360a837044ca0cc343282f1c3435553e787de0ea408a93e7077d50560b28120a8270aec9aa541181ae00cc0a881190d521a5c90a80050145503e0b08237068950363578691025e083c0c9829f0185502e01980db0cf910ee21d83cc8b17162c1f254098b1e13dc1f3540781ae00cc02280f90d0e1a94a0154058b821734229540383160452a00c0fb02fe04521e1c40d0b4d07be0f783c28da7100436946b98e561ae29ffc4ad07520efa9fec049008a3d7a9fdc5f70cf11a6e1df87250d354fe62d393f780fe14d29fac0f509094fce2208484a7e303bc24153ef825e004c10753ed88020fa22a4c41f0a914fae30b862109b14fa62dd85c508a54d562f29354a7cf1c9435653e582da14d29f1c08300f6120a8fcc5d523f14f862df85cd0529110e21884430b9d4f7e1178037008a053490a53dd848a4db29edc15501f2139409953d9896e131c31553d7887211f29eac2ed06894f4e01683e2a7a303e408a53cf83c608029e6c30f023d0c7611f802b23b20c7410053cb8466086a369c59307c91a66031805f00ca07cc36986ab0d324f26089800d01414f0e031805f001e004c9e153c789f205029e2c58f0b494f0e050937702294f0628283e2a77f01fc2d453bd87560f3a9ddc4c502414ee624193b780f214d29dac4c7079d4ece04880e301894ec611d8200a3f347e48f553af847a07fa9d6c19b02964e74080869f0d6604c29d5c5830b494876020921ca753127428753a78eb6196a9d2c6490c8e2d029d1c68f0f514e8617087b8a73f034c0689008a73b) (ReplayFast.packedGroup 6 0x6c01580250632144c1128cc103de3adc03290c308025594847822720ae08049e2830683df046cacc406580560e5c79a82250e720bd439a90c709ca01948608201068a415c04093ab03dd01961128319094e0e5c79a806500c201742038735218e0d1403c816b200a48fc2b290c527ae432239cc10f0632129c1cb8f3500c2089407b8025022e1a8c357873921824f4c8639525032655641a2807902d6031480295791c715566011801b0056009428982ed02194f4e203816f27a6563a9eed4670b491ce618c83971e6a089439c90c702de563c20693d38e6a16949ea946686330c6475b90cd2b060bd49e990c3072e3cd4016953b21821ce49ee90c686334334ac182ed044a00ac660810706325564315908f0b23164410f473989ca01940309423095a1a8c35486ad0e221cbc39c95950a4d4f269d9935683a7074c9e486c4ab3f111c864559b804a469aaccc16706891cd60b7834483df0ea403284e507b61cd4352871d03dd560e11290cd068a02042d455658b26087aa43c4e107c54f4eacd94871d6e4f4cac15487844a00ac660816723b20d14aac9487211d4f4eacc90c727a61384acd83971e6a0194030805d044a00b466090cd2a764304256923f0aca431486584fd235e01e49ea523fa47e55929e9c3971e6a018402e8225005a5674ab286c50d4a4f4c04083fb068a430417a9422ab3b159486283fd07c5566e1cb82250c361874acd834502ce0432ab2c1d303a2062cab28da4ab37186c30b8cc1060e415c113908f24224332accc16f07fe14ccacbc4f121955656032822507520f641ed83bf0b06119c2d2840b218907be0328061284612b40f75593830a55c2ac8d53b2181563e0b7958d881a14d2ac4c1851b4a03acac0c447015d1b0e0b7840d0a65163636181ca872f08942c690b702c20e5aabbc0eb015d1ebe0d790ca8b1b040c75b8f9f00c2089407b802b005a3304115822f211e415c866821f0b261644861872b06521904a9d90c10b1a02040b1815f218e4014256817f27ce10a4abb458da19a0894015822b211e087c2c990c3005a08bc82b8cc10b221cac19486412a7643041d482f50b06086c08187af0b1a3adc032806101ee560486384ad022e1a8c38883db09c2050c86581b326ad5606866822526d955fe0bf9004872f0e5c1a255698226477c0e5439782c24334abf82f502063adc7cf810b044a03dc011801b19820e5c847822720ae0c1c32a81432b0255a404281d720090e5e17a81031d6e3e7c030805d01ee0e5c802817f02261a9436281cb033242fa1cbc2250056479410d82f5004a0e5cac481ad2b1703940625589853e040c75b8f9f00c2017407b80251c724d5c0d295050d3e1a9c08981851b4a561e07591a6aaff433417a81031d6e0194030822501ee0094abf85a4ab0b031471c558387464012ab4c16100c201740bf81130d4a1b140e595690a0e432aac0c06500c203dc012957f80fa1004205840d080e430c86290c7218212b408b86a90e5e4ffc214842b2afb02bc6d2557b821600ac1838200aaef0554016957701ee045435286c500ba074c2b2847b218955e60cb8f9eaaef129c25683cb218155d61d583fb079555ce06d842b014555c604580a2aadf0fc41ec523d8296065491e8130aadb125c2a7556b8e1a1adaab4c193032a050c79a556787fe0f8aab2c1930336558e9d98e38aac3024407180aeaabf08fc8d6555d820605022a5c4970a95556e2048534aab308ac11390b7062a415aaabc01b00460212aaac1e305e5554e8ec8120860f0c5c183862aa7931a4c9e4541782a60bec8d994170231554603c807d0a6a125429b554f8e56547aaa6c40901e611f2aa5c3ad07995526204954789e20f8aaa2c44709820f2aaa1c0490752019aaa0c307040150060a89400aa7f024c04a85ceaa7b00d40e986c50d8e1a943458007022954ee20383ceaa730aac05d547d846651f2a9bc6c7039502f622e80bcaa6b01fc0a154f5806a53d2a99c03502aa0fe4a7a5531835a4ecaa97c94d12520dac4c9552d81c6469aa95c4950a2954a601d80eb0109549e204847c856f0fbc1d483d9077e1c7439a42b385660adc2e7472987da01f439493ff085202baa92c4e50261548e07d82fd0225548613580a4a9ff08aca7f523fa47e149aa8fc16309ea04faa8ec0472a371a24a8cc70d0685545e03e807b079e00bc1005515845e0cc41a1551387d20fac03e95118052031a9ddc1692775466e03e919aa90b0374a42550f812e0acc063550d839a477c08a52d987f64b62a85c03907ee4852a84c4030872133c1e55505811a02ea69bc31909a252823cfc79f1a6e060c6a154f1a9e2063c0c18c1ea75b139463b4cd581a24eb2653c5cb2a09315662a8ca719aa0bfc62c4c4b81a2312aa83c3ed27e653eaa82c29b27620a62a81c2fb02a6044aa80c14901f204baa7fc32f068553f63b48762a9f733e41fa8d10a4ab495465b54f9802607caa7bc2ff272553d690a86a9022953ce0718091018553c663e8181185553be6768183191553b606b808b01414ec62bd93b0a9d705a42628536a9d30e9465254e781c2034c6254a8399c6189c2e5836119da334c67b8cbf19160a8c1978349150553960ae8103024132a62bb859f19492b4e1998ad298ab32a462d82f918a932a617d82fd1951538e03f81fb024d53862bb859ea9bf))) (q (q (ReplayFast.packedGroup 6 0x2341f89321017907be35886a5022a129c29b413781ee058c0b78f35216e0bf408986ab0e1a163a00ac0630b2204d475b806501ee006c0168137022a1a8c35486910e5e07bc1cb84292b3e43041fb950b27fe0efc8618015080246b490885a5211e160c1088213053e128480280d1299e38e2250c15f02d649f21cbceb7026a1644031802d026e52f40f7c06501ee03340779533218904de25384ad2182432420384470795018e75b81350b2236941cb813700c6431c0aa81ef0b510c661f190c283df019407b83ed081607bca7a40638b22019407b8023003600b420693b52182018c79a81490632021429a80cd29ea0fbcacb90c286330524032816d0942401486183ef280d018e206859100ca03dc011801b02c60214066806329ea0fbc86184f90a69018e7cf808b003610340118163010a018c0a88153200a42dc361831901ca563c8628e3909c213e486183a90e4d04de75b8cc1026e05240aa81531e6a431c85b93ab0e5504de6d28397026a3adc07b8023003600b408a87c9019a035c06d80cf200a431471c840b0d860214863815f21ae430c2998136a1af3cd435186af01ee0094a928193018904de0128023003600b41f180c5036204da3e4cda5072e04d407b8eb70b22019401694f507da1f2421491c707ee435a8e3ceb7026a36941cb87c90852164407b806529ea0fb401690c7238e43041e584c12191471e01683ef07ea471c86150d7879a43023e4c0f7022a1aa434b80a301163e7a2c7d515217d14ce2c783e4872f3adc01684a7072e431c2569590872f129c09a80b720ae3adc864840d072e3cd40b18532872f0524206803501ee435c80280d7072e044c17e90b702de14da1cbc045081a019401686a9242a128486183ef07e243048628439079504d675b8135072e1f249e0cda5030a3e7a86bc16d0a6d1f26012802301d602bc18e90c7095a567c860431d881a1ce209aceb7026a0e5a14ec17f1f3d04d675b8135016e415c18e8f9e85270a4c2e0829c863b0c7479a814900ca009401181851b4a4324a9480eb234e02bc220958902da05ac1338429218a430486390b721ae0bf4a1186a90da21cbc0f98015077d0c760118f9f02fe06148028da502be54a209ac07d07da1004205840d080e430c86290c72182055418e8f35026a0e5eabf8f9e863b10348638155080e430420090c30752102c86283ed00fa03dc01284e5063a1c44357956f062f549422e8396826b00d403280251f3e06146d29531015e38e421493d6816f3adc01a8065004a008c05b8f351f3e1f2409a900502be4f049e98317030a3694864952901d654c405784412b12100471c8429218a430486193d781aa550a9e9c15f005a129ca9d90c1095a431c9e2c40d0a6d0c5e75b80b71e6a4f042c88135200a057c3e4806501ee0094011801b062e53d486080cd010a46b420590c3218a4f9c06d84292af94f06660815502a6431c85b957b275713ecac7459180564f1218bc0b71e6a04d4802815f0f923adc03280f70046330418b921d2186033402494f4826b1f2405b8f351f3e042c75b8065005600b40bf81352182101ca9d83cd0b22129c100842905ea1904a0894631b4904d675b80b71e6a3e7c0bf81510f92019407b8023003600ac9e093ab218a102c0428163026a431c25693c529ea035c06895631b494f1602480472186559484753aba7821f2405b8f351f3e3adc06f93c5218e058c20693aaa78b037c0bf815100ca03dc01284ad0aca53d4a868043072d4f0675b80b71e6a3e7c0bf81510f92019407b802d00fa01e406693ab218e12b4a7a804921864f0486553ab9d6e02dc79a8f9f02fe05443e4806501ee4eac25394f50a6a012427c90c2a75702dc79a85338a664d3e27a90ca8f9302dc79a802d19820fb43e490c3062e43041fb90c7247f13e41f151c7a18a1ca6aa490ca8d8705b4079955689431004016954721950f6e03c8344863301e4a9480f31b4a10ac86240b7816e430c094802b04020bb418c802b040210040168cc10b4a163c18384a107c50c5e20080250046006c015802d2a76144c10082ed0c824f1431540b79d6e0524022803500ca03dc0128023003600ac01687c9062e431c05b90c1080e54ec1e684a70a26080417a8641022e1364a3186a90872369490a81ef81b6431205bc149006a00ac1d481ef09ca011403280f7004a1a8c35487110d5e48541ec9525019a02dc1cbc1932b090c5e3e483971d6e0524022803500ca00ac660840d0b2243041d4923f0cfa1c44100872905da0c5c8e385830d860f6a91fc02300360334042816f216e0cc485f47c987e60fbc863859121810e5e015839704011ae622090c8872f0bb475b8397218e164486083a9081a052407b8cc10e520c5c8e385830d721b0e270852c8d7304cc35c83da862f0bb420680250046006c01586c3062e1694940934e8e530bb4206864106464f74ac74591881a00ac016953b04020bb49e987c8872f052407b802b005a4f6c35886a5072e4304a9d84a704020bd408b4397a7b61ac4352814903df07bca11431d8292011403280250816101c86290c128161ca46d241ef85ea0802032c065216e433411790570456423c112802b198207bc2c8831c83df0e5c0f7473982da54a21cbc065072e0bb418cc3230c3604320f7c02b00ca42dc1179057044a0802032d0cd0046) (ReplayFast.packedGroup 6 0x1f1c33653d382ee14fa9e8c55f14054f2e12982bea7870dc44ba53b78ba62fa29dac7850b0d4eae2b093faa69f17dc9fd85050b394c8611d81fca61713ec0a052c787f2038433e527d81de02ca25fc4bf09a618aa099c4e5020204ca91fc0830102086c91ec02b0281471e022814f0d15466e07380c72a1e4a1286bc15b0d151cb601c872d0d16002c1df4699a7861a62865c2fd0231430e36281caa1834b3c2cf50b78b76171c14a508f8de21b2282bc2eb00613cd60ef93ca88fb03a423e4e65a7d6135c98585109b4b039c3db4cc1a58e0b7499147c987fa0f92162c07d276d0af616285c705791ebe2b885eb0d091ca64fb87278ac22f02108c21108991c461b7894a889f4ef422746c38af20f3a35cc4a30a9d1646325851b25810e5e31488f328e10c762ea9428863302a412c809a842739948b3845d22bd08462f291a708ad04d60a493d080cb0484a33811e802b005403290c3026a3cd428290ca802b00b400a808300ca0c6205bc02d247d019609a8f35002a01fc041802d198201941f983ef218e43049da853509f61caa032c0150422005403d802500ca38e406281351e6a06cc8654065826a3cd405b806501a21ebc8024065832604d479a8f9f011a012410981031d6e00d4032868b0d3e54e485f40b7826a3cd40818eb71f3e02dc0bf8396816f04d479a8f9f0092084c0818eb7006a0054032831d200a55e4068868b0d2a1a7c05b4397a00a0c769878014842704d479a81031d6e005403f808302aa431c9a78534826b04d400a808309c201fc1098535218d084e09a84e1002a020c01684e5063107be04481ee826b0c7409a41ef819e028a09ad0c5026a053485b8015048a433209ac045002a01ec03280f7004a00b409a8eb7020a041c7cf821303de164409886b50d5e04dca0583972181164600a807b004a1b0a2c1c27d0b9d08468478239219907be06a8e3901b6369400a807b004a469ca6782530f5a08fc8664135826a40140f78135200a011400a807f00f6160c10887968b071ac435a86a500ca04dc860801501ee00b4866823f048a415c85b82fd2a76129c08b4135826a3e7a1e5c1db041d04d609a90c5063b4f8c00a4135808a052c07b819529761ad409a86b10d2600540418065005a037c91e8565218e432409b90c12a8a13046d28583079504de01c83f5242904d600a807b00ca0094016817f03023adc6d290c9020a041c18e80af2182110401c90c501be084c90a40b7811a01ec04180bd218a11f421480a30d72369200ac06501ee00b400a81031f3e3cd40228137200a06540a58135218a1c9c71c80d1016e431c3e480ef1b4a00cc38890c30e5252ec35a921507de1644860472989c2466c26290c88e2304d486280b7218e00b439440b7a1ae04dc80287271c72034409a90c5002a040c79a814b1f3e0654022806501ee00b438890c321925424860950b0d6a02da388c137200a1c9c71c80d1002a040c79a814b1f3e0654022806501ee549435a950b0e22430286bc137200a1c9c71c80d1026a431400a81031e6a052c7cf8195008a019407b83fd0812100c86190c721825494a8586b48e4f04d486280e90e4e369435c95608e4f005409a90c50f92431c38890c102063cd409b900502963e7c0ca804500ca03dc01680d703021c9c0e6950b0d6a04c4a9284e12b3a430a3e4c023003605a420480848e4f1c448608039002a040c79a8137200a052c02280650d8e1b24345950b07da431c0b495568e2304d48628015005a1646a8490c8826b04d4866431787fe021205ec08d017904d60168015020a041c1098137200a037c0818f3502963e7c0ca804500ca03dc18b867d0d5e04d409890c309c2549486381692b190c5e00a802b005a00e401b90c120ae54ec08d8200826b100407b80151f3e040c79a8137200a00b40a581950269084e1f683f1219a430c66083f507f2430418b90c6826f00540838105004600b466081650b22431410995572a52369409b83f507f20fc486690c1218e430c18bd3b5281218aa09bcf9f02063cd40728e390342022c01980cd008a019409b90c3017a1a7c864868b029e53ac86341379f3e040c79a81a10066011403280f7005a0c5c863814f026d0c5ea7590c88427084c863840d2199084e1f6807d0b22431400a816502063cd40228f9f00ca0094015802d029e0c5c86183fb218200e4361871109c2432c109867d0d3a07640d88e39217e541414f821b011a54e484747118072040c79a814f008a019407b81310d6a07bc90a4317802a040c79a814f00fa16448628f9f01ee009418b86af2a4a1b0e0c981a12b090c5e18b90c102063cd40a783ed00fa0114032802528160e5a18bc1031e6a13940a783ed00fa03dc01283a90d861c44357831707b11b0e01c81031e6a053c02280650cfa07be0f790ca8b2300540b28023003603cc042840b2199005600a90cc8b1f0394aab4583885255c2299c049249912860d781d884270f8c1fe821321890e5e6d2831dab024322109c0df03de4012108c19303b107be06d80d51b4a38e40d893b2826f19f409ac6af016f521c098406381de537a00aceb70046018c00a815102aa401418e90c6802b018c2c88135016e415c75b803500ca03dc011801b002a431c206831d200a04dc0428535019a038c07784e11c724314abc81ef0f2e3cd427c8f9f2186)) (q (ReplayFast.packedGroup 6 0xe6457f833f21f958c631996312b5a0d4e5a6893906a62c52b18cb7d05c22d0ab17c48b0c662e1cb16c5d52c5747ac9a6c7c10f761e8c902934cab7f18ccadf537b849a0dbc9bd922b069d511ea2392c2ab5b18cc1708b870baa47ac3dd92052b591ca6245945d0a7a584c8e48728ac530494acec2f106b9467e0bc959d0a8216dc2d9919f0f494d0e2af9200a5a70b8428d84890c9218cc1c3934319e24b4aacec38705c205e4ace55db8c661224aed479987121e62b13c1f126d61be418256258596180a17bc57f05ee196ab11c5cd058558862fa84110d09570620b95c0ac3f171c14c561da3d619b42f08a2d06ee24029e4c2d327920a62ad4c5712b510d4e1b88352ac3725f448089272c2e4632b0cd6130ec1585eb0987c0a91f08c4a47561586e219b2b09c75b23015846100829299d318cc244851b0c8e33a43d1560f871202e4728537b86de4deab06d1e926a1582e31995572b622ff2b04c38926c9581e11a82d8855f0b2c157472982f21ca2b02cbaf08d22f4ab00d60115d1580e0f1862aac0311a457855ff816202542a755fd8ca618aaafdc55b23b957e6126922eabef0c2c31555f5893a156c2a855f382fe3b42af8c03f007a0c9aaf7c5fb226f194c89b551982ba5462173c4ab0f810b9617382e50cf61b2c0f943538cda0d4c3dd55ed8eb656c2251d2230946153a158c0b5056157ae20285368a1b143c286849f07c957a62b884172b51579e2fd920aabcb17ec3994273936e09cc4e55293a5264692393d2050e4d56b65be91a516c955fe2af957e8e4f2fd48d287268947128c25295ad0b9d55f623785ed2af94a6694c91a4abbb577451d55e38322358aaf0c3e11d45577e3c295b4abbb2664aec8a22890311bc24091a4a87f1924a1f45998bee1662aedc64727464602aecc6530bf6574aaebc7690ee157568c08afaaba7158433c55d18ca6142aae7c0690061567e244959eab9b15c42f884170ef54d7e2b8935eab971bec3e355c9aa7e02c2ae3d2030b9218aa3dcc2e10c721ee2901c2eb2405571682b862a8f7312243dc55c3830a3622ae0c5f50ef5561690285d50cc6561420b834d0f5d1ee632787b8ab7f196425492c2948351745204353a3324814245817706a556f60bf84b0ab77013c028859cab73173414b46d9841e1b6435a55b78bd6180a9d0c649274112ae32482dd095556d62f586450b0d5136329944c99bb0b7466e55b381f6044aad8c6450cb556be8ec8124a4b300b40179258ab5b097c12d8030ab5712b4825474b8e96185266eccdd095556a62f88684a30318cc8c043538a8216dc1a955578c66555aa17c5ed2b490ef61de92c2a303191c8c053bf8f3a18123bec081277d183e2ec81f1285e15fc307877cab4f174c30055a588d21802ad1c17f1f5d55062d987a2aa73094caa0953923c60a52a65c5d3299654220f5c2eb03d556862fb86510b35567e28d84b0ab3b199c3b087670f4648d42da8356895718cc25541eb84aa07aaaccc5bf0b9a0a6a227c45707f6113aacbc03f00760a4aacad45d0b3d4d9e0b8817913154d0632393409763175c2e98bb084e719249b3409f813e178c1395591847607faac7ced31b82062c8125589832240921d6c3ad084d56162459583882e1502907c5ed241d56061068700aaff0d8c2e385cd0cf218842a84ebb9d763e9c0c28daa889310d422485ceaafb1da43024fad9f5a36cc0c09016aaf73ebc80d81811b6d50be2e9942eaaf306340c78d52aadf54fc057556581da02caab1c5bb0b8a1132aacce49204a066c7a555578c8e146c32e5549a01a3aec0bf8fa687c301441f08030aa8f17142a855458e9a1e42aa1c163027d33866708cdd0d1d440e8878ec7095a440aaa0c2992ac20af2a9ec48b0a8154e614c956126ad54ce07a93e8aa5b0afc91282c6aa4b4744924851485df0bbc1b147018c8a17ac2c392bd0cb51646332848b0f410cde3198590855b093c170820d066e0ab43728700a863185ca1852e784aa4b9aa91d2510ed215fc1348602aa4309748ea5519820604faa2dd45b0286057419155158bb618dc2bf52038c520bb49018550aa1f00bc1d993da83d707e40f5522f8cd648ac91746e3841a1b8c91354c58cce5312a86c2450b5109c61258270aa1318f4a7b5443a886180aa82c0b101260d7a36fc37504960b2c8c682710dbe1f1a9b2d42924564d92a7bc33f29db192432d54df82a254f2732c4951cc9533e1179518a9830544a8654bd87de550aa0dc15328354b0632592c0a687193c9a145b98bae16e23dfc6670f7d52ee0a59514a67f040c99f43c3848a0f0a9fcc40d27f11c0e3268702a2fb150c8be52738b7a49ca370c5ef0dc1073e01a81cea7b717dc9ed534f8ca64d3a099c14f0265432e0a990caa95f054ca9140bd81aa02f2a43c0d92a4151c60a795248d73108c35c5467844e53daa01c15128054ad632292b4a75719449d5530b82c64c2a21dc40b0875508e0b6955a8633108418c5411847a5502a04c2392ac94e4e1139392a587174c9614ca78b7a329aa03c18129d9162e200858a8f4f17c43d3539184764e429cfc0d5273d4e6e070939a8f2f05243cb477f8cce1dfa9ffd4c10dd524263e88908a7f70244a9653bd87f64ef29f5c0e3299d4f7620294aea3c7077c8f151e187f64782944c03f25114f6e3288ea2a0af0bb482b53d7a46a) (q (ReplayFast.packedGroup 6 0x294aafcc5670a3a260aaefc5770bf21cca847d08f03950f260b783a6823b190426a84d907920472aedc5c508a95756333824d0bb21deaadfd2c32b3e0edc28b84d4ab5b11cc91d559f8c6219625cac46f08e62e52572c47315c9561620284dcaaaf04b4535411d823a0212a9cc3b709b953de20b93d2a89b094c14a537f8c6a53da9bdc51d0acd4dce8f084daa5f34be408b537186d22a021edc07b07b515d632a83df0a1509de13b82850b9d0b8e2ba82e30d1d4ce61659370a4631e5430051dd867e4dca370c20d0dc1467e087831e99bb093c37a4c638f8247b23e8c46912d11ed60bb8a108e1f19fc97846fb85c219948cf46f78212051237ac70f069d12ae1b795f884e71754331863323d64c8c3e187c124a21d6cadf417584e62d34139863302ea2d0c59685d5252505d6139893902ea2b5c99687c30f821e143ad944d169619149bd417584e605d431992ed06fa475451f85c7268e44dc59e86472c610c0e319959e855f0df499c427382ea18cc2538649055e0d941be8273160e264419f82dd02220c0c37a84ab0aaa302c332848b18c512ae0ba827309563054157837d160e0cfc31982dd06ca264408883030df61ed4ad844ab82ea0abc1be8273160e0cfc31982dd06ca264408883030df61ed4a2e855b23b909ce25382730aaa1f42139c27328ba05d433182af06fe0df41b286332c3a1f0c3e087850eb612ac91895ef2ba912ae37b8633067e0b7425583030ae204444c747d18c660abc0ba837d06fe58743e187850f8209cca2e86630fa20d941cc8cdd24632c149138a7e8fa317ec0ba825d055e0df41b2839b07320afc66e82072b6a2c12139c175055e1f4425385550cc60dfc1be83650c660e64b0e87c10f76584c9028cdd124e2bfc57d848b26a214ec0b985610b6609ca66ec649067e33723e8c1750ab60abc1bf837d0fa10abe0ba9197055d0b9e2dd82e68dcb17ec91842e7a7d211542018482855f555c0ba82af094e58a42aa82e714ea2c1c4c8811106e63b4a173c2e7055e05d4324863306ba0b6ca9c937e85cf48340ba42af82ea555c319920d06be0d742e386230cf2157c1578a75160e2644609833f06e6183a157c6490c66198cb0e82e70f861f04372875b0cb60cfc51689b704960e2c15747d1ac361f443e0875b2c262fec57d5557a67205d2a9ec5b3240a54f2a9cc48b276b1994b1653a1aa12301a5fdd50917f54dfe55e85ef0c66302c5369359859647e2670c07905b10abe53f89b7055e2bc2631d43f19c2528463153238ade4c8c9785341867e55ea99dc16b03b14b86026804b03694776aab8bfe9a2b4dfc3e047d1a65a4bc458142e78fa22b1c5618a7f1a2a15bc19f837705cd345656392f1158533c619f958099d311a45964c9d85a654e245ec48b09122fd23dcc13903aa06e2394c46916c91c9e32491f50eb656d4197865a82eb18cc0ba87b9193a1c9c5a68b430baa47ac3e087bb240a1ca45a5958516591c9e0ba87b9070e0e143938ac7143257645ff8c9d1816122cb098bd30ec24722393c1750f720e1c64e8ce90e4e22f4aec84a70a5a0b8432486670c664d643e093a10912146c3d185551a2922f631988bc8e4f18cc9d5945d0baa47ac3e087bb2c261c9a674c2e10cce18cc508848b0baa47ac3e087bb267648143948a16993b18cc6788c9d169a2cf4323963123b93276678866705c20e1c64e8bff1432157ca2e8c150ae2576a64ed2e10abe5174319866705c21924253852d26b21f043dd874923324d041b893a10912146c67487a3073a16d464e95bd0ef14e863e0875b0f861e145fe95b5065e582a9acc6670c6658549a0d63d0ae2263a970c3871416122497087c10ea21d6caab833126814b86319961511d54776b0a893899e333c45a68387070a2864aec8ac699e318ccaf791370bd217dc45e8a8d169617548f591f90f860a8caef48bd870a2b142ea91eb091b1f0c3e087850eb612323dccb870f722df458a86490cc656b4b1747b9962a18cc3dc92e091731cac0a247b9abde44dc54a85f7170a19ee2ea91eb091f513c913448dab620cbcada4353893a1544b1991dc841705c47e04209a31619fc9ac834e82eb4ed41a986332c2e58ec6788175169a24e459e96150a36191ca3441758cce0b84b1e81752bb62ffa0bac2e10c9218cc1b896150f724e843e187c10f7622f445c8bfd091e12343c287690eb646642ea85eb2b6a180c300960b0cb20d44104820b068205d433d92c6ac7b576c4be563b893a44dc2ad9546919f233c9135633883e1562b0bc667094e51742ad855f0a5a585c5a6963317fd585ea2e855f0ab618ccb0b8939289a1f04b0a56178c660b842ea961706e21ee496a81711415585e253852d0cce25f496988eaa76b4ed45ba8b870c66585c8f653b5962a19245c383530c6658ec5c295ef226e47b454a85e90f8608349da563b8ab65172970c5d516ea18cc8c092e10f5558e60b08140ac6f093cb105635873e0afab19d2d3143158c63e187c10f0a1d6c9bd8b4b289b51742ad961316794dee31985eb2302161432c8b3d07a6145c679c55b289933c6253852d0ae233c428d8bfc86a749d431984a70aaa33ccb18937b09160d4c32487a30e261d843e096332c6a47b45c3563582ee52d2b19d1ed132152d6a5a8356a6f758c4253855518162df44c28b4326f60dc4536911d0702) (ReplayFast.packedGroup 6 0x19241dd822f09625934003941aa5772e2c2378b5504122c62592cb8b0c822e8c5af820916494a7e2f79358a5331ef4978524f8a7e105c5c751f182be143a8c9c89f114248045b543bd877a493c962509f845e5452724c70f0f552fbe98e8b8e97d3148c0ba4bdf86da290a5dcd145033e399a5c2c75b2b3d2dfe2ed939496df432472482a5213d2da62af9348968b093cae04b3785a60a4a559c38127c129862b7836f2baa1f0c92f4a05a3e246924efc36f245d25de23793950f7a464a458d2f106591efeb0693948cf7176ca3245ab81f6118e0a8956887831754a32432d8782190459b832d15662da430b85d50b560df497692e5283a298412485c717d219ec502838b0dc22fbc75183d3177217bc05c933908de118a33dc641116222bc5b4862d26861efa2d5cb69078219042ea832d156618b45b7824f0b56281433d87bf97ca1efc5dc467b8782190459b832d15662da4316855f28ba19ec5f745ab8c820f041968ab316de093c59b8b690baa18b42d5922e8f7f47ac3dd9205282258c45f793ab17bd1d4690291990f7d16ae1b88976865b0f043208b370c2e0cb45f2932f26922dbc2af855b17d214b45028bdf070e14747e0817112ed0cb630e864107820cb450285ab13be1eec902875093bf2da431691ec8ea314fc20b8bb88b5705e49ba8b6e865b19241e08b690cc6190431695d917be12445f48bb90a3a4724a3287610eca16ac3a8875b065a18521e0c3c102e91ab6200823f0b5112be31692bb2c2616b43e091ea878312bc1e08b8b16d21ab410489df168a156c2af8a0d2c261f049b588ec93bf2e2c1e084af13be593c35649df96d212bc5c583c10d5a156c104852313be592c2b449df8ede1db4b09867f26d625fa356c52316fe156c2af8b7713be584c3b796490ad1137e20f8550895f51745c243c19716148c1e092992c890f065b4841b0a462da417a862d0f7648143e08749091612c41e0817f26a1106e2ea93948783122c94f84df26a23a3429d876d0f82106c2b38749095e12c41fa80fb02a21ab41e056518c3a0d72259c035007212ca5c2cb8502e9593e1048b44ac9b15a42b3815701be546ab25c1c312752e165c282090a462da43169619169d59260e1894cac8f4b942e38678970b148c5b4862d0c3a58645c287b2ac8b2d9c1048b2eac3319142ea946aa89f1754ada944f23d5514eb0c91a497e31024a484b8d81c20534a8d4b698c822fc45b48b8b8c3a2e161be835c96d32d441048b8a93c326b4165899e929f252410489368f672da45c28b8d129e1ecc4f081c308de15aca29876cac8718ec9434b8988f645aa5bcc55f0a911ece5c685d50c5e47ac3d98b790c8e2e1428e8b88ac8311bc2ea85670f7a47aa5c4c7c10eb6567c5c4563f8aae45aaa29c67f25e22e223d9c7b30baa2e323d9cb85171a2da423787b30c5e514a9f7c60923d52a5e20f95f48f6717bcaec8a968d9f089c36746d78d661b5c9f74747850251f2181c51b0f561ecc3af87470a624d44181817f0ad11afe012817b80f2047a00bc0170d7e05eab1ec0ed08ad58c624891c8ac2b5454af4d24f25e156268ef8118aa3b321c335544d81f253d2a20d3b3052d504633295e8a6d718e4b0a42ef83165622130c26105dd2ec62ea8bb0a5ef17749b552d383c65042660c63b198149c601b951ca4cf0b4ca26517f80f616a27c6c1e31f19233e93390508ecf233c92b474581320eb2360c48b269a19ac2d585ad0f461d848bf45998ca216620d4c1c302e21dfc36081a884e71d843b387a3246a16d41aa420b8bc212aa104c17504161d1424482090c66192417082732c625852139c27312fd318e0f28222841705d42918209094e14b43a2848909162fe44c18c630abe283c1c3820a98c708240ba8523094e14b4a2e859f22e91d16319864905c21d140ba8c630b5658c48f54c638c66199c63147458e8a15bc10484a702ea14b4291927118051d16324866705c218cc3d0874502e94af62fb86510abe19e2938c5b30ade199c68c961325a61d8450e878f0abe303290fc75f0f1d13ae024804509d50d5e1c38356981f58c497842098412156c25383528e4b01f497b46e78ba61646acf94412c6508262c88633094e1c940ba85230aaa1b9c1708209070e284c4fa961508de487a104cfc302e2284c4fa837108de082455fc76d0acd1b9e0ba87250b2218ccaec93ab0dce0e145608abf091a5852373c6330c920b84938824f257a1b9c60752718c662b041b882090e89321e91592568e4b164432482e1131609cc4c346e786e2175437a4591891618cc253864905c2199c0ba86fb24e205dc37385550b22321c3925271a4e219240ba863309161bec2c888f0a6030b841c39300ac6717b42378600aa7b17ac30047458f5646a2373c1770916199cb0a87c10f7654f43d1446388c61d143735631a57246a2247c48f25e14af63249227257a46a2b17c6530c5614548e881632c571cac09e52718c661924245866705c249c42d5962aa4e3122c631c7a318c51c9624586330f461d848d289fc8b23192417086670ac25174291848b0c6649c42c887a30f561d848d2959f17ad1ab639286ad02251bee1c386faa4af0b8492b53a38ade4e8cacf520f8bae483aad3c5ed08de569ab16cbe30a3a2f6ab0ec255043552d68c5875f2969586e0ba8becac2f14745f0560b8bae))))) (q (q (q (ReplayFast.packedGroup 6 0x146c323832d077a0adc0ba8017035227f4607896e811f0adc0ba832d056e06a428d845a802f071415b81750352064c24486470a360cb43168b1f08321eac3d4875f0e6e13ac27485d30b22511c5e68b33113a0ee4332853b26a20c0c10482e30256023c00b44198c8e146cacf41c58352191c15b851b09c20cb4320861716d2157c0ba852d28ba167c0e283bd96fe2e143e041c58ba619842c8914323260e1459941a9865a0adc0e28b7f0f821d6c5f48b1b065a0adc0ba81c516fe1f0417a862d08320cb415b8175038a2e7425884b316562a5c1de81a889670adc0ba81c5065a2dfc2ed85f2838b0adc5f4817509620cb417a862d0966082459981c52756219c37341c5841221c443a81c513a112ce15b817509620cb417a862d0c2e12cc58b887510e2291c45889d0948f1584b2344b38c920adc5f4817509660cb42e985ef0b22567c3d887690c060b2c4b9cb6b25da2972433c6450c922d4a258c97310ce12cc15b832d0c5a12c41c0929f148e082451d497390ce0adc196862d06fa12c2433c4b3056e0cb49d286690ba617bc0ba91a925da1ec453587692c4906a60d48b228e93276c10489c88cd319a45a044b3856e0cb417a862d09661d249978867168221d443895d913a205d4458c1c51665219e2e98649041205d45f4859116d51d260ba8be90cc3174c5488661155919a61048b7a8cc319242c844b3865a0adc2e984b302ea17cc5bf44b3865a174c15b82f50c5a05d45f48b7f0f861f043e292510e921d6c29883bb096646a43308649213e219cb264009845a0b4437786690d1600240f94671808e1b3a1ddc3bb0af9071629181c48833148c245874925e248b43dd920526a256f496242cdaa8e19e215bd305249e0b3419685db08324bc43e187692c661eec8cc92050c5a51b415b8641176657644f89331164d106616682b7065a190430b841916d24d242b08bb52c5a2f6c22dc6470dcd106620c82cd249e0cb42ed86411402116c1b7925f0f861da4b1989f088330b34927832d0c82106422d8bb508de12bc4b945f3a3e658ca22dc45b059a0adc2fd924f065a176c32092f10f861da4b1991371765116e16682b7249e0cb4320862d0c32191c28e91810dce1eac52a8bb50cfe57945f74419859a493c19685db0c8218b4126836f24be48bc3e187692c662c9a166c2b7249e0cb45c586410c5a185c5b692f10f7648148cc82cd14be09341b7841917c62da4501820b166910669a482e5140615845db963117b90b960bc93530c2614f2166c32d249e4bc43e192512a2a07b41668641056e17ec316861926aa2edc2f691f905922aca166c641173e493c19685db25e21f0c3b4942f176d0ade927832d1716190431682cd05ca2edc3168641065a2e2c92782cd05ca2d843168641065a2e2c92782cd05ca176c22d92f10f861f0492887850ed21d6c9619181083218042398a9d03522e8415b85f288b7116c3168641065a2e2c92782cd05ca176c331856f0bca155497887c324a21da496183b708321804232844d081e1dec1278aa288b718b4320832d1716493c16682e523422a8a20cc5ef15451056acc845085cb176c38785db0ade2f8c5b68ab10ce225d2166d24f065a176c331856f0c820bd498293390bda4d0c20f88b10f861eec928876923324b0ca8a96330c0618041db803911562ac416582cd08ca093c52f877b0bca0e044ba84150832116c228837105ca4fac5ab93d11c9522c6458924ea6871904196924f26724d0c2ed8b9f0e1f1c3cb1953438bb650bc3c9867f26394ce6927832d0bb6190499c8429176e2a8c5f784730bde516299cc641176e4c14196924f0bb6190431693390ab62ecc8c087ab0cfe50ac4b15339a49e0cb4320862d25e21f0c3e092510f0a1d6c9619181056e517455185f317754c16927832d0bb62e2c3208b6d0e1e58cc5b0470f8e1e1e4a95ed22b24bd4a662b781c70f2250ba927c641177a493c3208bed17162dc4196861726922ad412785f528ba2fcc2e996330c8a4a643c886e70f4e1614a08851717c20f4c6798be6a49f19045f6832d249e2f9c2ad8bbd17c24aee323851d0dcd493e3208bed17162dc419685d3177a58cc3c9875f249d4a668fa87952c662ef2927d4f712f1468694f8a54a33f17bcb1251818c8e4682724c40107c917ce32285f30b09071e3339636838b174cb19846f0f2a1e6c398875b0a6215f42bf86610ada0eec11781c5038e546a607c1c323024c149bc4b9d8c8a303a5cdc07b01852d5e0b883548c1b1914a2f44b197d205d42ed93950f861f0492887490eb654548d4866103da183419e919f09612c962ed95e90af919c620b85f50ce12c7e724918093cf1734226495597d215a2257d299247506a619686410c5a2c942ed81a9095e279ca2e93ab0abe2e6c5c7944b173912be0d48b8b095e274c10489c0895f2c944aa832d0bb618b4a2e8561252612bc5c8495583520cb45928be916fe1f043ad895516371924acf495593824af458f41a9835205d43208b9f03532c945c5832d0c824aec5ab81a9173a4bc40bc87bb240a493a0d4c64125762c9419685db03522e6c323851d0b222e3a0d4c64125762e2c5ab86170ab62e3c9a48a9d163606a44aa52bb964a148c1968b7f0f8a14c495d8566a58b148c5bf87c10e9212cc3e285310eb61f0c92885db235215f4a8a86610c1a) (ReplayFast.packedGroup 6 0xee667c80fd0772101c9a88c43230e31142e185cb188e0b0c9278c4105460cbc5488b25151d0ee667c840726a215e41e683e70082170c2e485cb0b7a012c072879714ce0ee49ee816d08a64874359809104720afc06143b999f20f9c3cb8a67080e4d4430f86250af64ce465183b918ea4c3c0d681b10a1e10f43674c7599f2101c1de46cf98ea30dc3678cd104d632d2651c40714ce4ce49a885cb0b7a0e7414c4a6781ca012c20393510af20f34a9d85c90b9616f40b284cf243a114c9fd823f073a0a523cbc3e701ca33e420384828d9f299c5928a6a87cf33e4652840726a2461cac88cf901fa30fc3cb8ca5080e0ef46498c910462326c0708c5302a600d42bc953b094e101c1e6804b008217242de857b047208fc6478c8d19fe011c3678c9f27ba114c048803101ee045c35486ab242a533c8df833307ce31aa367c0471922038462980350a2e0fe499c8ca30d9d1e5e2bc8796994715ec13383b926611ace2bd85790096024401886250c4e06b4086443d81ca187c3128577230a143c0d6815f03b103f667c86b319ca03f467c843d0aee47842cf86a79a221174681443d9a4633e207ec57723c201042bc8c9908ba326c651840326d610f436183cd184210a401980cf03de1a5435380fd2456327c1f990d718d6471c11283bd1949435e05a804d23f903f625386250c32314c26c813501fa31aa691c4031869345e0a4944c9a0f0fcc86b4cfb8ac20762672c6b312d62c944b74c7d86de19aa62dc2ff18a32b7457a836f14511ace67c86b318a232842bc93dd29b24ce46524c518af230848c487979942133ca9d8ca48d6733e4359879718a2133c36194e5016a1dcc0df855f0aa931466288c2b873a316c0c381851855316e60d818918b5314660f8cf90f2e33946288191073a31f2672c579099e54ec6454797816a01042bb91e119ca01bc2038405234249fc07b810301060e94a5b94c70f2e3222672c5c90b7a15e41e68453186b03cc2414797808633ec61a8d1718e600cc06783f30342053c94e94708d6733e42bb91e119f233946918cf90af21acc22383cd0ee6157c2ab46b39a0e03ac2bc86b3245610140b683cd09420764ade819301aa14d42708c8918ca31cc9ce91910f2d56ee1b887668d6756ecade80eb1912345c3598d27267257160b281d88d67064c0d780bd18e61a7c08086b328e156ee2bc83cd080e349a691ccf92b76348c9ee93391a5156ee2bc94d91a45341e21e85792b76320c1ce8ce7030e3184a6c8d06ab7b10f42238d06ab7715dc8f0845d19cb32042bc8ce529b233ea672cc5f030e0e74672443d8af2100c21e4b258c6e2c92ac8d36b1941560e0b681d8aaff03ac0ec53398c4a15e430c8407267254eaab4c61f0c4a01340288510a697012c9a5555f88821562aa3c1692ab5549608191faa9570d2419a892ea19713142aa468f83661442293c40b090513ae220927c877715dc2bc84ea83eb1024a7541f397d2149a07fc235056a1e2207ec16309ea14d2050c08b01b20282009c6c70e121b1436686a502a600d411782fd2196044c1a18007002603fc07e86490c661a2c0f981f50d1e17743bb83ba99f3538467c42818c4e18641408323276102b604880aca9530b1c9e382c2a11f037484782d0a907338c65b82f919d94efe06880dd188530ee9df8195032e30eaa2fc17f242d511e3e0941b8eb64dfaa08c04b009e0b1a8f9c60323e619b29e8cce3065e32fa9e3c5770af608d410f5395a72a324a9dfcc6b034230fa37ac24d0de94e5e2e185cb057d4e56a548c8ea6f34e5c68f536b8af252aa9acc5770af6520a616cc2d186612b460d4cc3998633328c4d18926a7062c0c08c50a6a3090c1de53438af656428c3c577048a461a99cd46307994ad695c92b4a6633084648826b191931a62bd857900e2573a61ecc69187a066c63c5305991a324c17c8c94a313462462952c5846a1e2227cc3b709b510f621e83cc87cf15dc2bc84f907cd48ae264922aa57f0bf4a0d5283870207fa661cc57095a330a927c2390f1148ce2bb85a380fa01ec2d14e498aee15e4724522d8bd618dc8fc522b880a1b0a8fec10324fd0a062bd82812b2146862e486250b7a15e430c8403080a114c26c83d0a3270034a0145878c8a18c495f8586a287313c67b82a719a5427e6278cf7055632fa836c2fb05fa41b26d8c7251a2b10242414c0f88160ef25f7c0172be24a0a5d0c0d702a2062c0e54b9f82ea22a25cec0c703692e2e68a866a970b16843c187a696ff177c3178b23a8b24a5a58fc62f2c312c6e329849d11612afe55f8ab38ebe19fc8fe8609252d2a762fb86512b750c161bb932d2b960c1252ac03f2abd02de1ff80b7278d22c602680510a292276311952490eb0b4c14b4871aafe188c31482cc90cf0acc3db431780a20c5a3c5c0e507b60e9a39bc46708f6459a0d5c0b903551986332943b0c225702320c3870f15169699980c28b13065c72a451b8922560a04fc5d70bde0b2c9df809e89d70ff41f344b385be18ec37a42b78c960ada258c0170b921094ae2445b802e12742ad86532b8e57d220cc7bb0cdd0ef62bb85a4838b094c0e243b9847e07fa196d53f01590c0e6d8818120290b8e0ff8320856f17c42c441c58bf648ca047c08f0cd506a600b803f007a0c92095c9d90412271a047d22b06a9005e04782b70352)) (q (ReplayFast.packedGroup 6 0x31cc011c16b015a008c93e844127f609041ca402387ce02b402e816b007601841db86250c4e15ec30c847d0d0e10240b6852f09ba016c9c88287238a0c84011811e80b711f429784a700ba0334343816d03b2064c056816b00b6508c27083bb02621ac438e8533015a017402f80610c3e189428a81b10d6655341d48429077d0eee07b83bb07291ace66280d3189114be02e80cd0d0e05b40ec80ad081211f430f86250a5e0e941ca853303621452343c47d015a1acc3438d268d67017423e8061076e186431284d50d660f9c0b583950b7a172c14a803b0c4e186436183230d9d1b0ea7194b7272e4faa359c39d00b911f6056805d02d6033403083b70c4a186422080af0ab20094aa684db08fa05941c0811e88fb05ac05684410ab2033405780250c4e1864312956107ce017403083b70af6136c0b2811f06424e440fd8c0f19a6034c62743e7874601721cacccf01a63132056c0ad04830e9402e40ad848201740b5803b015a1acc9d9424180ba03340b281d9074a187c2e180ad036219e2056d4e718860354664405d82d6073c0668061076e187c2e486250b96189c2de857b07ce31e40808395193603540708c3f1922012c04880ff077655849fd9391015a323c086844d04ce32541b0805d292a327c23e8241239632942008c97193214441a4833509ca2c4a23ecc95260a4e54566837112350e560e7816b08fa073c1ca816a87cf05ac0e783e70d860e561dd8c3f01a60e52361c3e7039e05ac23ec02500c632821f3c1cf18f205ac2e58627193603540708c3f192203fc0568c8f192a0d8464b833506922c5a02ec1cf191a03fc64781db05ea4e4c365805d192d0eee01d857b0af24d2a0b5c16b01b20f9c23e81d307761b0c6628c6d01b2333427280cf1886073c64880cd0db205940ec81b119a11b6606c8061076e189430c84db18ae330c4b8818518f51b0e23e8687039e53a20e9c61f0c4a074c288447d88fa05aa1f3c16b07ce11f606d81cf193603641d28cc887cf10240668482872b32443438ca483a70ff4a5c416b82d630bc0e78c210a660f9a0b5c1d3039e308461b8395183206c423e8c3101c2309c07f8c250d86306c60e8061076e1894313861902d605b41408c29185a136c611832505fa2b4a361c1cf184203340ec447d986e073c6108395183206c40e9805b019a307c23e84292b06307460d80f900c20edc6168c2b27cd11f60d8877308f90e5606a839518610f9e61880e1074a309a0e9c1d31862038461381cf074a30820e9c1d318320e560698395184d074e0e78c21019a30dc0b281b103b1073e06b81d3039e536c1cac6871871073e0e980df00b6172c31385770af6186401d9391072a0f9c0568caf0096024407f8ce723f632ec07b8d1119060d8436c8c470d860c9c6308cef0d560bfc1a481990e1a073c4d894ff036633641e18d0c8db3037c1ca8c7103a60f9c07f8cbb015a339c2e5862719060d840c194ab19dd1b0e673803b188e537463082ff0225017602d805d019a0cd4a06439581a20e540e98687189d14ce2bb85790f910e560e98091019a031c14f8533009600ec8fd80f701fe1a1c2bd939100b6017463b8cbf191632dc67b8c4718ce05fc1ca81130d461a441e583a127a10e56633857b272232dc17f94a7072a33b2343c40b26a114ce0e98091009600ec8fd857b272203dc031853287b30ea41ec453383a603fc02d805d019a32cc65e8c8903b60654063829f19ea0cd4188c6d9025d074e06e80df277e3104664809100c6333a0e6c6930d4a464c0514061a9c233e403093dd1a4d03f61f8921480c3538436181cd00c20174112853319f231949b580fd0af653246338687297e07fc17a831104ce33b40c68a6703a630e2533c533039a1a1c2bd939126b2531a361c1cd0a66534c343d35924a907360e68d1e87a30604ab842e3a6b22a3a0f7c17f19c9073667c857723c203f467c8c6526d6344406f94c902b24de42bc8d030092299c61c803319b61a1c34586930d8e07340c982e30d860f4403e8429014607bc04380c5189d0b8e07e815919f231949b594c914ce30e466d8d1101be4de4681804900661a2c36381cd03261a1c3528533094e133c3468c6709c20b8ca01816101ee04fa533cd03009203f467c8c6526d6344406f815926f215e4a6c844718ce0f4401a84a719d514ce67c8c6526d64de407e857914ce32e42998d111872037ca6c844718ce0f441e68035094e0fec681804919d71a1c35294011915339607d94f4997308942bb857b19c608ac10f8cbe8a6732e407e80d714ce33e4632936b26f2336c29984a7099e537c633453381fa035c0198cf9277a14cc6814cdb81fa06046454cb981fa33e4632936b299132d617187e4994708b41188cb729a6338a63ac00f041d3196a708d2698b732240bf8c64989732240c18cea988f0134a924c458c7a589a620c0dd01ae309a592c4e50d192a3e02480471971299e0ac879782ae336a21ec2250f1249521f3c0df18950ee66278ced196e1a9c62d42e39a3e4eb468140fd8772349c1f380fd077233e41ce83a3074a186402085cb0c4e16f42bd8579087a133ca6c86c329860a6404182e2887b189c30c83230d9e315421e8c668d9f172c2de857b0402080c98786b3053110f66768cd30b9616f414a8cb727f609a461c819111e903f61dc80fd189d) (ReplayFast.packedGroup 6 0x1da4b198843173e0b2c2a988310eb2231c3f1856f168a221a2efc591113e18ec2ea91eb0f821d6c9bf88648033164400d8019113e20fc31d85df0bde225c2398b228033006423485ed00362dfc42540198fee11a416585e3049601c400d807500320b642fa841100ee10a423f8ccb198e460c3c986048fef00644118834803301c403b842908fe006400d80c7007e11a441187f7195a32c471590730bae0a9c154920f2c421e423fbc01900e2006c0638591007a00ec01f87f71bde20a41498ecf07420be4761482987363b641538eb88fef164417f82fd104e43c401d8db3073a1fdc0c59016904f00ec01f839907420a4a411c5d70b2218ec8f584690bae17d4a2c481d8b9a1142138c2cb04e1205e2ea96088fff1754326c38526c90ab632682ac8b23006c41b885f00e2006403b862f10b2205c06187ff0906214423780b9250e164472f88570ab6215240bc859003620dc038801d00ea01dc241885108de164442a93ab043a21742d390b1041a21322c8c85910be1754323851d0b22216a407c18b02fe359a406c5d325310c0631e83009013006c127824d104d017e02f90f905fe3b2a15bc20d056d1fc620b8a048fd70bec75747e78bca114202fc2f900bd1f8e01d803f04ae0dfca3b47dd807a00fc00b837d23291f6e1c0837d10591b3e0228d168cf7005c1cc95f0895f4dfc439441b895a455200dc01b0835119e2b79244827f09b482e401b827e18bc367849508ce19ec09f862f003612ba2f9c5f323d51b3e367813f003601cc01e804100ee136c28b85352bb2203c40b87d78c5e5902367c467027e006c31686cf2bb212bc33dc8bb118e225c46684910cf512be36795d9095e226445f870f8a3a5902257d2f10f821d6c257918111251b3e4078817103a12be2ed870e88cf04fc00d803d0082125c25784d708ce136c2a9880f102e18b440692970bbe17ca257c07300ee57bc29a413f8036208c468889f2bb2230428e8647027d119e01e8041092e2da430b84da827f1b9c46b401f892250ea00dc7eb10f2064c039803d0036007c020807708ce14d409f84af092e486c26d86170c5a21ac1f1807300e2064c0ec807500ee16a44bb86cf162647b43e187690fae1f6ca1787dc8faf00f401d81c324c635540d08f88895f00f403980770a6a01c40c981d9007612bc0e187d7116a22da3ebc193038605cc2b18f86895f1f9c3f887e30c5e176ca2587dc88cf01cc03881930fd6076443c803d008201d403b84952bde119c26d861d0c5a4dd42d484af0fce4a1c3ee44af8326070c7c481711012220a233c5fb0ca619e4278801b0326547c28b807100320314af784950fd621e401e803b007e010403b848310da25dc367846708ae2c4c96784c3109e11442de85c1291a473ca9683a105b6081c18f87d7105212bc33785b70f7648148cc82e516ae1f9a427c5fb0326006400e80750b9a087ca9647d7909e222c31d944e895f20a433787bb0f8a481429892290ad2070c3f344678d9e01cc03881930fd6076443c803d0082155c26e801708ce20a4aac44678fae119c25749778bf601d403b839b11974b3c957486d84ba4cdc1af47eb832617ec03880190fd60974436839b018a0b0a436d20d0fd721e40c987eb00e601c40ec8019110e05c41b888cb10da0e0c12980c50dc921b60398071032607643f5888702e221e41b888cb070220c443c862f041621b2465c03d0076497243cc8d1032601cc038803d007601dc0ec87f7038621e429a88c1116b147443dce991b0e06147c148798fee070c03980710326076403b95ef113e232c241846f02e63e02233c87908ce21ea172d2290b6e0b92459c1a11e4522be7f382ff202522a631484dc914b185c31084dc914718a426d44af895e2222448cf7d1c3e3c62434c5d512ed20260bb81731011214e74d95c31f0920be81c95ab1d35204e6a18e93030239ea3f0c1571d891b0632993a888371b043f081750d821f8440987c1083621cc104888c90271f843ad85230c6646a432488732c8221923f0c07300ee21fc29b88a9116a1f843e087bb233221fc45a8b370eb621a46078813105e0e044299509115d204e17085d50c5e0934994834f10261c9caec88b3114651742af889128962292607c86905c22cdc317807300361b3c417824d26520d3c40995d90282228c28e8c0f06623d2259bc03b007e0d941b78b37105d1f862ea942b0fc1303e32493a69627176c2f0883294cf18bca3646c180ea01cc99783450bf6097401e804100ee0d7c1b1836505b6188c1cd839d0a6e0b0c43585550d8222d453391028d8301d4039834500761b04434885326821f82435c07100322da406246c18c7200f4020807500e60d1403b85372206198c038803b26c21eec902848308ae21ac3608e8d0c92218a435c86b067e215a569c3e3259d299e439833f10bd1bd62f086f4936318c4a2247c9a42a1c8236ccbe92c311b3e16995968d97013c02585cd0b8a0b1a361c0e72c0d1ace07491d28d0f4ff40238f3124223dc22c6c5510aad14be07483fd2a220f9226fc2a505a111f68f293570435035606a813687cf4e2400b9552877706540a5858c872b4674120c4b9099618aa0b5c17512e904c6978894c815b09e4974405f85fa3b5a02ec33f2561016e2ac84df0aa9008e0e7802318d6016c63880e1074a31b202dc16b29ae))) (q (q (ReplayFast.packedGroup 6 0x1dcc0d78550988b448c1a48fcc988717042dd9410988300e401b80331b2130fe15189a2987340547f582fd1d2930de786819b1c2d29de76f82fd220129c683490ef05fa3b3252dca7714b629c2617c2eb03fd296e31791ed0f861da42ea963314b530b624e95fc8ea74b0430487529857032c064802700f6086a614c02528a912c621184b08f7b15ac3de866e984f194c9a44c25a3c2574260ec62b09aa30661db8060981f191c8fa875b26be1614271865897df05cc0e192210a7d2e7e76a82fd20dd197619f86490cb9027e125809e968b02049814b37847e09141924b258bae11cca9e4b23ab0a1362091c26b280d041eab6854f020e048a000c26901a608b415382d100024ffa431c2532c3920de07d92be90530c84175821a8daf20a4a9b4133808a04cc1f9929c8d3f0dac41b469b8bda11bc589442b8b7e171421b953f2aed0c46ab9842b0d35003e1be8862801b08a436b869f0176003400783109637373413790769627159caeb8600948f075c0ea8084940b047c01581fc92ef0ccc1dd4833806600e46e8474b806600dc01c80351d5634ec2238ea6860b18ec1824489906618fc244874a88ff100c23f48f381da0b62394c037008e526439446d183460534198886d2ad646ca008d46705fe1b4435480108e8308841118083005e0f9222dc64b07ae17c420b84910e82117a00cc01908b512c600c84b0862f006418b411d8032047246cc0192bc1235e00c92008947006425143e180320f8246ac0192405234600c9056872f00641cb48cd803223ca463c0192859230600c92ea917f00648be48bb80324a0245bc01924e522d600c91c4913f00646b5489d803247fa289c0190a25226600c91fa912f00648bc4893803246d2447c019235900c600c8030810b0064042488d829e2c92445cdab21be10ac86c488984da09a46c94887829a1a52441ca4514ba0dc447d487f8c4a54e403046e5a6fe1b943d44879858a549a439c6250c42186c45c486f8032102491b486d829a04ba39bc4290e6d1e2e073878a90d7194c52340fd809203f2414c33510511dae0b6876a89bf034c26f41cd81ae07321ddc10107750f9e0b483e690cb0124683486385d22fba259c36b09652186314889c8ce300dc338485f8ba650ba42ec6312581216e3328b4490b318e494948438c6e210a2eec5dd1889035602180d490af178463e44a182be1282415c62f289d00460a480108d8703ec41543d987de0f621e5c2b50d85089e11383ca8d83156c3604855802e4bfa428c01725e50c8600b8320864f005c1934323802e0c8a343c0450d0d213e2ad8b1a909b094c9e4484b8ba6548a424c6631981211e11692709087198c99142e78b8a0b9a41fc6652699183e31a860e8dc717ac371483d802e516a3a3c6652b811b9631a943e8d2b00e4a5e411384a61b92051c31b0e8d006e1189484802303e4089400588561cb434a80a3000a004400d40fd81be03f241cc42b07a120de33f918b05be50a42d7834e906b0dc498048338c7e4e12418c19f034e3c72109c4e5042520b67af845d1ec9168690c928f0b4120ae0c3950290530a8c11486d6864b005c192482782fe52ba411c4f52629202601a80dd0332517a3fbd24103e51f8e5f48a030a3a27fa3eec1610a0f04f40a185070e551f6e22a84530f9b100c3c1c0e909050286136818901411dae3b98534848305a412083e68eb3054c06b818b0026476a394c22d05460f2a38bc03301b61a2233dc1af0279197e32385ed07ae16143c1845e8bc710249fa43d181ae0f422efc3f5229515f601a80331a7112be323851d2b3d12a62f687692b49123615382a52145121e7208e330546394a156c473243248143b5937a85370b4c9ab82bd23c642da0d4c0192472482a03bc14f029a443a03ac01705da0c9a039c4730e5101c638b92350eca1f1c2a085ad0cdd00fe12e82be807b0cc4a80401d9cba0aac856401b807210ac1fa80668033006400d82db0cf606a200dc07100e618dc00d803d1072007494f882a803b209c00e403d807a01c403a836f007d01d601f803d003a01c41b888270f9901062dd85c7053500fe039807124be1f043ad801d067a18dca76403d807a01c49788072807b006425788610c92007419e807100e618dc2ed856f0cc6005c01e80410f861f04928875b0f46121c2be865f0952145c26d887e803b006403880730c6e12bc00d803d007e0c7c00e883d253e1f6a00ec019007e00f418f838106ca01c40398809055a006401f803d063e0d9403a801b003a086c03880730c6e01dc2ef88390b52568492f848d1091177e00c803f007a0c7c1c084af0036498403880730b2318dc94f42ada57a0d3a039c4af1112006400d803d003a00fc03a80770bbe16441c08073043621bc18f82c9070a0cf4a8695a10bde0ab446a459190661644038836f0bbe178c3c9919e8bc701c433f866e8bbf006c4234591962601c2257c7dd003101ce039801880e3006c425801900e20b24165883500e70e04acb407180ea01dc2d4801b109617bc00c801d00ea1f74446821b10e6093c1c295a10dc6236201dc0b90712395a00cc0190ba6175446b40198bbe00642c8803b111e58cc3ca875b26fe218a01dc5910c6a177c0388077090600ec020845700e62344b1987950eb612ba039c5ed003601cc038807500ee198c8f591f90f86) (ReplayFast.packedGroup 6 0x66e4218e1103363c1a762ccad073e0c9a753c19d242d3a367768dd91ece44f40ce8ba09cf7005c43f816f009e077c2898b23060e14d472fc655073d390607e8ee48247356c79381231e0d38ce0a881ca9c5745b42b291729c3f037407090488daf3bb474f8e711d6a3b7c07086d69bf703747388eaf1dc23b940a5822d0d291a666c680d90d3134b606980d91a591a667f98f251b1a08b413586990d9d37d696c83e3076613726f7d349018d2236022888c9bd3066c7b846d7833a1b5a6cbc19b033e3d6a6c8c57b0c4e07fc1924ba182a256245d04d879d021b4476c4d8185460a9c6f44d6b82c60502242d3f3090a102426d472f8a0a0512368c1010da104660a9941902311a8674f86cf1e490ea60a8940103de1aa4005872f077d0c461d4831087b316f42e48450817b117405e86a107b1359e6c381891f050c3e00b830f0c5534e602480471ff1348e69190bb045a4192691c22f0462416a68bcd171a4608a484d4d23a17a345e11582312129343617d82ff20c121ce0e59243017513fe27f887299c30c5c20692de968b10fc5a24cdb856a1c6e11a821a8d5708bc19894bb0e0a1c1c35786cd29f204ba1bdc1872b660d24355871b06f532760a48331007a2eeeab58342964f4ccc0184b1982e652c23cfc813031e1e7a551cbbb164e489c5514a618caa14424a3c5710dc9245e2378b189213061c0c48d389027360440948b39e063df40cd8e0e9087210c0d28199034637d2421c891032e06546fd400d854a00323ecc75d11660654701475d9f0e22cc713408981160224703473d8a3a1d74b18470f8412258a303c96d244e2432098c2e9026225421e0c3c7006104c6174894b0e1e2424174892f066e0bac09885f70f66088c1068677214904c617483c11292188c33c894302624724b188609128e158494388e082631d943e28130849717841258663082e17d4303877b0ec61f0c8e48609268d181e308860728c91c3e17483c1129224bc16d870f2bb2251c327849110862532387c2e90782252449788e10c4617ec33c82db12961754324862f23d6336c41f8491128d0f061748943078257bc4a3894b0c5e1c3a1e0c2e9128624bc3ec833705da24241e088e1017223542ad894b028a251c0968dfb252211bc7a943c192120ba448b892e866f0ba41a68337125e0f0448489510e7a252448bc55f28ba24563d9890f841a20aa39ec94b0baa250c317944b08be59044a383d30a2e15848e843c185d20cdc1e0863112990f0619b82e912960cdc1748951066e0ba467095d906990cde1a683c12bb20cdc4b7899113064aec4c943378c460d3419b83c12bb218dc5b485fb05d60bb4313873d12d225f43f789850bda105c94a895b113a4d544c68a6112011cf631786490c460b6c39e896712ca12449da473d8c5e175448792df07a6117c4bd92bb1229117e23785ed082e117c39e91ec922b18bca258986921f175431796330f2a1d6c393918113010f06311834d0c5232741e08561275619e42f4890f126224e449e862f0baa1914b19879523ea5182487c385122a244c48689170baa1c9c485c7952c650f0664e8637070a2454489890d0e1e243a19bc34d0782242c19b820912ea25c44b189338a3a1f5c4bc4337926224d44998d0d066e24f2686c93128ba157ca2989369277227422843c1869a242c1e08637926a24c449c92bb12750f061a686231216199c1c28637122625a44be8b69130a2644248862f0781242e9d5859e8c6f188c31b8b690abe2434487945d0a9214749fc8737121518de31b8d0792ca260c67fc62f0be717542f946378c9e18dc4b38cf9a576261a31bc49105b6147467c896b12de18dc9d14cf9a57633bc4c94ce5926224e449a8937127a2446237845a8b432444489890b121a243c2d08916993b24fc1c28918920f0e0464e434d99ca23a4483834d11e233ae1c3893e920f23ac1c3893891d323a41c48387120d23a646d838511bd0d362ea8ce50cce188c2fd867919d618bc67c88e70ab623a447285ed28ca105c8f686110f861eec3bd9205069a14fa67cc62f0a3a59044724ceb870e18bc675893519df18bc8f687c10eb64602675c55b126e4a1c4984ce585d2188c470892f071624249a4894b12a218bc66d8ce1928e1474b20894299b7156c4a49287128533663ec836f0ff1139e24884e72c61334644e91b88353189c0d44ccd802e57da665c14d01f20bec08b4cc983c207f226ac61d0c521352663c15502b2056c7484cc5897a1552661c72b22f522ce0cb88b2998301fc6704b859256248c5c289269977382c7bb819b1dfd32e683a90fd05fa3b6a658ce7d1efa062c6b64cafa05e3b6c0bf8fc298fb009c63e4cad83ce087a64cd08305fa442a64bcfb11d0e0bf47c84c7185be31c22c0c4730b01323e0c281811d291ed664688eb0f6a2772646cc8d129605cc5be4c8d82e205e44c24c899aa236e417e8d9698fb00941794c7185ba2c52636c04f04720212626c7691649006e0ab801a9637078c10148899112313252cc5ef0bda17ac555426f9dba447c6e6819114b104fea3a813f04d209bc6d6413f827e365a52ccedd223e41dc58d8c6c8fa311a455447a58fa2256a37cc2e1049a1e922c0c46914b10c0618086f90b0131b617f88f498d711bc4904c6180fa020c16c407380e62d742378b54989b41ac1358dbc988f)) (q (ReplayFast.packedGroup 6 0x2bfc94a8afa950b2a142398a8c8adb1dc42b6507989e25172568cad108de2b5a53bca7720f13d9617880309e7b2d342378b329e533d9479c4ad99e7a43bc19a90968b070a3c2c14acf94fa11bc53f4acd8b7e56e253cc4b71fd20f32367c05f1d5e1b3c794480d95b22b3c5668ad1101a29e28cac1191dda4434a0b9128937326e44db403b976227b457280730fa200ecb048bd308e62e6208cceb9218a42e417d8118a3230e143814247aaaa47dc123509fa13e1f42000ce9f20223fcc81990291c520bfc00051018062144c1da50bd82a24642722c7d1220242f41538e44a327520c572445b88b644f47eb8349225146460ab8ecaa30f058c29a8083247a0802188d0411b1a0c4481d506ba27a0a8c8584e939bde06ea745caf5161a1e9c57e4ac9955a2b2455d885d159511e6457847901be530482b447988f2325c8338ed51d5a0be476448af915e3a2c74882f91d2534e674f8d39230e4072833ce3323be5002830d06720c23b3c17e906aa30f054ca7a5067a0c20bec17c8ea88fd71fac833515b80be41c286ac7b316f61e9c5b550599d7242e417e9058a10717542ec960aa0df1754a2c932aa0c7046488641ef82a207ba22dc7b316f62dac22d8b80a0c3418c76182ff21e138c60248047008638c280bc035007200cc6a34d6184024f3c8414d319a6235822efc5df22b60fbc8a740db894e036c74f901720c241ba79bc4f1058a46ba750c231045a3a82716c04504620cc47168721072505260a48e69029a3a4277fceff0332065479b4eff9f42067477f508593ca27aa839c56324f255b2572d6010d3311bc57240fd8d323afc69d8f3b026a03f41189072826b3bb4746910d05fa421207ec0fd0d523bdc09a8f6e9e7736bc86a819d1e75461620685a9218201fc84c4d7da5a235f284ad1b720d141de23d90450fa240cc80882a3200141a66b09068a0eb167c7a1505f876e0184aa592da844b08941108d169e8741dc85e907720e93afe0a581571e8534c606e8d309ac334c407080d91b09343e8868eed1a1e37643ac9084839b1a940e681351ac136be6d790bd20be0bf475f4d3b806a00dc0198d3a8d333fcc80e90111d3e0bf434c4f158b3e4734808909501b23c546c2509ba136404287dc0732c0218d432c87b10f561da433f95b7063a30526fac59f1c7a3cb476f8e891d9637d47384f71839a1b1270fcfe3032a3dc2002d1c1202240ec6c68f251c3e001286bc7d921ad42864f69048a137473484a8b93213537ee6fd8ebea1330ffc9254f3f9ece067489e4e6182de0f0cac684f10b39177e1f885de9b2f365c7304bd58c3221fa579d0e322b63bb47eb904901ba41dc024814903dd251e5a78f2f08de2bcc5e18bcb17aa12444a34f2f9e5e43ec7a9833321412d3e5a88b1f169d3cbe84c8f3f065e3cba84cc331066a42627fac331066a3fd28c1ca1d163e286a8bec9b71396532c50a4df586620eea421cdf5108522a630e88a89bd3167c03987d113da0e248198de91cad00462cf8223002145ee20493f0a2f30bfc7af517393d627744d589f7101a28524f3c5c113cd452e87d8fbf1ea625dc850510b85f21aaa4f6c0730fa227944f689eb101a27da44cc10d1131440e1f18598a1fb167c0398ed71d120d2476f4fe98af249621bdcf1d202e053480b8f8120423a5c8158fe906f543666308cc10a69435e6f48e189fdb068c7bd4f2d9c661b14352813528023c3a6f7c0e3012237ba726c0e301224f2c0634e2d829a04dc9ef8fec9bef01146fb46a1a382473435040119bd238dc6f88e051c5a00447264efb808a3cb207ec0fd22c538f606e80df21c5381e06e8e3c916751742fd92ae912342ec4594837a39a20da421c8911086381c0d38efa9e2b038478a4e219c4238f24dcc9b90dce26ca85dc195033a3f126f9c65328ba42ea459c8431166067c6f94e6b82a239aa85dd1e10a29425684a9048906f3a7c80e8f251fe63e248198331106d3f9e11682311fcd38860708e208487090c7725077845a08c483b9066800b473425386cf000a053474884c52035001625386cf000a11ec851ce97098a411283ad07720e9426e06680d908fe361284ac6a107e24102841c57b0c5541de1948d16a0eb08bc82f49ed93da11cc50a5073845a419a384c7090e3d41be8e086cf1e393cb602480471e5937de02380431bed036e06d90612039036e06d846520d3470435040db81b63632830c22f1fe541769d8823b2c060802457c8af1fd30bec17e8fe8a0b73b2c1178eaea0af017c75746fb89221bea80ad0151f42069c77f5015834a068479b50138aca439a7fcc0410cf13ad63e88edf1be20aac75a47e1998e1f827c8cf09033a3f0278ac0df202139be76c819d1cdd20c64f28a188337066c42188311c0d05260a9815102923c526fac8431166067c0ce8df29afb37d42cc4b9388f211d42388b929a6334c406b80df1b4d34c66be80db2011033e6988e1b019e35f24f2c47308de27927b2d0b90662433a418c831205539ae0ab814b1cd538f69cf939b1c793d7e0a89589039534c606b80d11a6136be8088ebf174236ba65dc84319753cc62ea862f23e52cde00b8b372356169a793c04b012e07842894d8784be4a141604a9b9d86361c73747d195361f445504e2181a63882772c5a7153a0212770c05107f6021276dc0250281356e6ad826d1e8d) (q (ReplayFast.packedGroup 6 0x2b9453b892513ca20c458f8a16973b177c089803b15e52b0e74f8ac315ca407417e8ff297072e0c1204b938aee19448d58b83861a46fa5a7c18f1ae92b468128d8903123e12564c92713220dac4a54ac3a38e3a7a54dcf21205e068c7c24947957e25fa492c199033a3c3a246c48d090d1dde75c81871f4519c6aa49269153515fe1468310879303e497c4341863e418413ecf2f135d07ae7548fef0316364a002d1b7000a0b1468a86770cea099c8c2827d099612e42648169213214d42cc806f01060fb41e4857f05ea046c9768777074e1dac250855f03624d5c5e782211df607ac4a3892522da427c1a08ff521190d0601b8d1717261f44722807315860d041c28671214d2b0e79e951b06e205347a74947815222741084777862a0c2412085bd0c7b172c14a457f823e3584012829327c238b21e4d1b704fa132c00286750792158c90d956d244616fc2e684251fea50d21e4d1b7000a0b4c1d083a504fa05a48c290990b3213241628d150a2e157c1e4811b08b606d49f584570509116e0b481408793047ca44802517390a167658311212e339213ec005050a09f4147d2d127ca0f2429a427d850a2f548db9185000a0b1468a86770a2e39343b583a327ca12842af81b1010610148cb9357115249d4191822117562ec40f6828f04fa173c20787ff08b61d3455f445b8ba654542bf845b0c7a251a3a6c5d30ade29643bb87310e9a1a143ca87c10c02251c9968ac9049e43524a3cad10c921dd23ffd275169e251c5618c1317061ffc5814bb1a7c238b40548bb1211a017c572909715a92eae149845703da2ec45d58e7b0e6247d4a8a857f0c7a3a2a73dcbb114b21e543e08601222a3ad4572833f05f64cac79e4e4d850a46dc8c28005058a345433b83a702de14d404184051cd6393473d8563092e2c8c00b83449cf7020c33a906b036939369f580911c9a094c3d68e7b065141ae1d38bd505aa0d1255fc7750c8e19144c0497f931a264c677897e924b0c442d0906b21c50b5600b9426850b2f548db8005058a345433b8517074a0e8416982d527d6463c8cd82ef0abe0a142f2831f06224184496891f124e2afc49242d5a36e001416982d507420e941649185232e46d496892cf016e0f8c0da86b90ac546d628b8a59124606d44218df510b9248e162804d02c6021420288a90646461c6fa91b50ba6180c3ca87310eb618c42bf805f124e460449151b5925254bc8ad51ada5a24b3cad083e3005e086a85ec2790512173a850c311026941de1888f2f19c92f3eaa385170526115c80881ed1fea190c3ba8bab969e425c5cacb95179e2e542348baaa02316f42e582989feb05a48ec93cd04813b2e8298de1031e44c2738c3111e5e18da735c45705de38f6188916c9c5b084405748e79d9e05fc7da485d91de23b4473885d11c937d68299131031a3bda6c6c5bf2635344e2dd961e85df344c1778e9a9a27563c0c7818d1a9d0bbe1778d8894f340a474f81911b1900168db8675058a345400284cb099205a429a80830702047c01291d90b7a172422680af073622da002d1b7058a19dc2538bd5000a0a1c148827f051654fc2e780af0852107c224918514f20fa42b18193058a34541ce83991a262b4c41b8e3d1e5a37ea69cd045236a3f4a689c3e90ac6064c1628d1502c606cc29a93570bbe4e645698141247e03dc7188d171a26381c85e92169a27345c7108d3895a7414c7f0817f1ded29e696891ac829339ac0a4495f9a2e38848198ff3202240044af87288e8b06d42af874492bf40cc7fa8f2490eb19d436bc163284d0c463d2847308de254a146c95f01fb3a7c6c681851f1100168db80fd25a200142b186b915a500168db80fd073a0e641cd8311070206d40c992d1058a345469884a7230a4b3cad092d907c60ca422b8029018e0a7c14686d7000a3cb431b8edf1ce20cc476546d7a4da257c8e08d551a264122091c1231e390a3622b84a72a923cec00240fda36e0e741cc839b06220b1468a837f0702129c9fc80fd0ac641cc90d81130519131e79686d6851b210c01d90a11dda49a46fa40fda36e19d433b839d07320e6c1888193036a0dfc1f493f9058a34541c084a7051a0a7c0e28253065221d42f284c701fa5524716840514f1131e1f493f9058a34542538517098e38b444543e987fe0fa2716cd310bbe03f4936895f1aaa4114689ce2d20390a369fc8bd5058a34540639513004e096404c85cf23420a34253822320ee257c07e427b84f64bf2687cd131a1d34d69ec8456862346dc1cd8399073a0e041628d15094e145c0b180b7230e563429a8599159a0fb4202956d2342158c44581930366044c044cd3101120c4469a8fd71dda37c60bf90669a6b2b943e882a714ed0c4670c8df11a6a419a044ce9f1b1a3e248248089030a0c428e3cf81238b06146c251bf82d24a928dcd45d0bf658d28dbd45d27f245da8dac17f1dd146ce12992eea35b56842cc91bd0b2946862f2845292bf49a477b488b88ae5524445895f12ae257442e89529a6b062c69a4a2f8b76494a3bac5d30c621dd4acf4a299456296c517885d145146568c29594a0f341e42cc5097a12e44f256dc027012e527256acadb15aa299c56b46cf9a2e1b3c68b8f2f23291b3e5728b93040a1b3a84bd10d06623d9a575caeb15da11cc5834aeba12e2c7c575509788e6) (ReplayFast.packedGroup 6 0x353a002c1e3000a20c416284c3098a12d400884c10a2e09dc05485e504f215dc2e593f92a0e0ea41d183a119520a54a6e81ed128d0ea662e861f0b96189c1918d610f5a31541d282d3258a4fac21e94d118ce32946718cf702a2073c1a0d3d12a3509e613b85e503c6001425a84c30752171c339862b04f20e84969829484f300140088277086e12d426083a90bee0fa41da93f904f219cc6f784c30c5617a405481e3106213142428517081a42dc16483a503764c540dd831f10862174656917d068211bc89989b306ee27f2206c831050635841d388d100de4f921d4c279000a09dc008843703c620c426285830cf2188c32883270e6a0014418936d03c6131428b828f851e0ea45848b1f161509e6002801104ee10dc05481e310620b1426084b5098619d433b93870c56507c9aa858304aa09e40b793d50a6a0c5c037910084f3001441884c326da004413c855303c6131425a84850a2e0c7c1d3876b27ca06bc96891c30ffe0ea62e9831f051e2b5431886490cb21ec43d587850cfe4d14745428f80be1fac8ad4277800a20c426184c5096a0044242956104ee15dc9fc81130f12427c68842778022001416280af012a12d42c68011000a0b14057809504b255840f184c30a2e19d433b93870b9e1744144948d0aae157c3b5954f074e210c0b7917313da14d49688a591625078e002839907020e7441884c109860044145936d052209fc14384c5096a121425381e3085210dc13b85770b86187c0309507195241d433c81cf1a3610340a883a90d2a320213bc83126da145c2e786730bee19dc31583e91bde06ec98a85df03760524421885d195a257c6fd817f1fc5078e002837f07320e041ce88310982130c008936d052209fc14382c5098a12d424284a72ac2155c0578025084a154433b855f0b9e547c68d8b9c80831a9c627401180225174002801100820a3c0f188790bc64b4429a816302de4f942fb8577098a155c169855f0a8a0c448c7827720c2066c18f88dc83c74b4425a84c3235613042f282d303c6114479b92ce83c756648de81e327b5178e020800500224b449f284c508290a3e020828f002110563cf88131212578c7394041800a00441c0837f232a01021e4c80f1ced0b366b4818b1cf1036e0bf81811a8e35246a08d3f04621a52020d2d1096a130c2cc86511fd20f8a01dd1cd079241a2008c0050982131406d803b058a1f9c1d082cd00220c8c31186791a2a5082008c2cd0bca1f9c002883101b61304008804d02c6461c43784148023036c653803b059a179400288310fce28bc16985e3058a12d426184c504ce145c4068af300825664a3b824904aa0b240dc879f10ce004446f88e111b61b8c4774af3994e1794169905d0ce606e43cf919b10862172406c7e7000a036c653803b059a179426093f90bc612d426184c50a2e2034acc8bf108a120362f282d303da417433981b923362032166c0db000a00ec3f383a1096a13142ab8af30646188c1664af3800a155c06d803b096a2bccacc8550972b55e46e2818b1dad2bce06d800510f200ec41887e7145e0b4c2f182c5098a145c8c381b9019237a48938843208e1d3442e4a2f84ae4d8c8ea8623279e3fe23f3c5e3000a00ec26080db096a1f9a406c75d230658547c490291d3e061c47847e79b1a0e9c0b7853508121f9c2c6474d831a063c6a545e3800a20c401d80db098a145c1d2942307460a4c68981ed0cf20e7c3118643038a4d8c1918201230e078414c85e503f23cbc893880d0c6e0dee1b48377162d07e63ba8b948077001426093f901b612d426184c50cee0b143a683a507420b4c01d855306f60c7c191828103f20bb413b889d25c2158a1bdc5e50cea4174acc8d1508a100ee1d286770cea178c2ab85450abe032401d831f050209da01dd38704ce329c82e803b2a9e066c687837a8e9b00149fc88310cea130406d84b50986131425390111b1a0a4c31592d31ac20bb41d38ec50ed64f940d7806f24d61d342f288c686f722bc572837a9063020c9fb474d9a2e155c2af876b07d211ec77d8d310e9a1e7c1a6c34d0622452a3a6c1491a62405c74f91c10d4248544098d550d52332c80e40db87360e0406d440d80c2317c62c81570d29036e20680db000a130425a84c30e9a19cca1093e310611d361628d150e99238647488e0937305fc0c08d528e9b036c002840d0cf2190c260854906fe49d41628399073a179428b8451081e17342108acd03da0ca48dc9187018e1ffc0dc85d3108621744dc874d26d110361c0840c906f16ec2e385c3199a0a5a07cc18b1bc500f674f91c102924074792804501f2485435486b5022e00f461c440d87d2001426084b501b6155c9fc8879058a0dfc1cc839d098a129c2a8840d230e2b32418c6791ac228ba206c1b90aa249e45ce40db800a130425a84c3098a129c33a80db0106103420483ff073a0e041cc839b116e358456687e70a2e155c2af954f1062428441b40dba772036a561d1891586308206dc675000a130406d85e508a20e6c25a84c30b9218ac2e685e5052e33340f193f70401036e1c080da879305246989017239a3a7c8e08d55008a0f22561d353183605fc60f40db800a155c2af839d07d219d426084b509861314253851727f214d41cc839b00fe058c6988d61106221741888f3f01b520c62ef8ac315e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3207ccbd50a2e12dc9ec8ccd195a07ac83b40db906200141d1839d128d022604484cb02d2563426484c52a8e115c06d91770cea158c91191be81b7036c044948903720224002816910622814ac684c501b6152c43c84b90996047c08291ab0056522428b83a3073a087c83b8867211a2b9488a82f92261036e43c8089099605a426280050cea20c4ac691bf140a036ca4f83111a21036e43c83a3073a464c8b64089800a098c06d84790112103498a80f8881b20c439a40f9881a105407c440d90624db207cc2c51a2a20c428b820501f219449a491ac81f3217470f840c8113022423c80db04c620c4002839907360e0ca2e826127f207f498a945d07d20b1468a84a70a2e03e442e8e1f1e2903e6a2e83e9058a34544188429094e1b24a10907501f209e40648adb018903e669d8d31007a03e46fd46c98982233a23cc0db011204d690d856281b7098c1628d151062022425380050a2e064c06d813502c602dcac685350b32101410284570aa61a840a0802b01ee0d1420a821f19ca11e489e90b1065e443223cc47911b91a8622b84c307b221d22eec675284d04d613181b901b6064c13188310112129c0028675082a177426184b509821cd48c28831058a34541ec862b25ba103409a88dd01be3cb482b45dd800a0224131819301b610541628d15106210a425384571046101496c814921820814206813511ba037c02f81cb1b323dc4757440da09222bc46e41cd972a29e206dc263058a345404480050706036c0b18535080a115c1ec84c3284e19d420640db81b60e6c1cc819304c6022400285dd0a9251740e645dd84c60e640a480db058a34541cd8d31000a0d940c988310112129c2af81cd25a2168422b84c3096a46ac16d92dd230a18dc8d686a11e860a7c79d908f12fe425c79685dd11b907360a482c51a2a34c44188429094e145c9fc83e919ca081478a8d3b212e072c36286c9039a416c72040db800a0e0c13182c501b61032367cdd10d2a374a06dc2630cea036c0b1958d15862b4c261942681b7098c1628d15073634c40028399032620c404484a701b64b442d0901708ae130c25a91ab25ba46147a1803d051f26e41478e8887930f2440781811a7d168696c92ce81b7098c1cc8149058a34541cd8d31000a064c41880890852129c9fc83e9040a34ec56984c101b641d401e40db81b637ec147c18b1af1098e41880050a2e05b41ce93e5074656349688205051d046689491210eea433487c8ed71e9e017c07081530662546a04fcfbd1dae06146e2408990621cd4044945d27f2046404f8879000a145c1d39083059243649a4835b0c8616840dc82630622270447142638a2e098c893874d208d1686a2e9187082a0c44894906118a22e1448f4263a1f611cc2378b97163e2e6208cc09f011220c443c80050a2e05b49f2876b07460e94ac692d1023206b48c389091166098c26184b50aae311c0a085c90e56190c3679061027e28a2131c54b04c60c442d090df20c20b2c47a426390ce2b94722906d21f904669f292d1080a0fb4418851704c612d42ab84a70aa2171433c820520ea190c36790611452222479490c50eee0462367cae500be07e2131c831094e22949a482210d9e378477b81912261027e0448831058a21e40028365073a027c2ab83830732098c02688d6875309e42348f2f208e0ea4575c9990596268a131c87124120324131409f858a0e741b28089106221e40028399070651749fc8aeb262a027a575c2c5081907ae0f59052813f4824130857f0192210c04f440da41206ec0dc80c702c63b6a044c83110f2001428b86750112103426185570abe1dac20a831111c628bc39a89c095ab3cfc82449c193820e9a517c1632a9e563468849c1908648941e580271e5e4c84830891a881b022443c80050a2e1034177831110460e9c8f39061123e249c49088df1259238e47888eb11ca238c46fc62f25ad208e0b7958d0a6a1014735440d811219dc41882c510f2145c1d293e50ed60e8c25081b1080a4b442af88a906ba4abc110907710ce2bac3e8807306d22dba044c67710620b1443c800506ca0e0c1ce8399073602242ab855f1046103406480c500522b6cab3888ba5a24b3a3a2c7450eb2352c0c08e808eb305fc0c58d708e8b3e046c2818521451036374826384c2210c234809f84363cbc4e088df1346027c4cc4089873a00141c182c5011241cc0d9840d11524dd41b18263018d103633a8bd50cee00149ec874506b24b6a0f5c1eb081a34246828ee90eb23752044c39b07320e740028383106221e4253851704c207f451788a926ea0d8c2e6956d0ac646140c981b502c602dc29a859907da02244454a2f97aa19dc33a840527b20d6482f49ed8b7a172422649e58b7a172422a494791b60c8a1e0c89d0782440243fc87f1a692426ace814091c35074ace8b2691bb31ac49348db985e0c7a44cd045224a063c6ea48679fa644940c48dd490271b44864480d8b9652a23f5c2ab21211f9e313862511311e7e0c38f848f1352040dc46e38c8e19243228b3e8d4f0e7c65683208bc718bc960446993ca421423489f6801b0ccc006458d8f6a3ee2242c2eb064911de02480451e3510f613c885c800b0014296440d9d86062c6d943a99b4e062c75c4279a1ae1d7213bc48d0fa1078e236847713ed00469348e850302) (ReplayFast.packedGroup 6 0x3dda04dcf350649024e7b19109215a3974006c14d001902262e0881c80eb115c01483ce807b108404d4001800214b2002c599043d00060008169000a4b4429a400580020014262803b8b3e45da002c00102d2131426484cb000a00ec9fd94a3094e19d433b9099058a20c429a958d0166469c968842913ce27b40128241237e0c24656947f058e436468b916d21d603848ab8f6f222a221c8b14001807a00ec00282c50166469c01480272ace024c22580f927b6001401d803d058a469c05994a30052559c0448093089603e486c802500ea550c3b584c1004e10a441893fb094e145c9fc81ff04f2000442e40f98bf64d2430f953e8003210c0008dfb02fe06347de407580760014162803d234e00949fd8074812700ec00282c5294600f48d380292ace0224012883127f6145c9b6859900ea1dacaa190531bea224442e407580ea05b40a081be8113001416280b3234e0094013842910624fec253839d00ea46dc2608399073622cca2e821d27f238c468b81ff0bbe4c540a4895f1c0e37ec0f78fe280eb35ac0db403d800a00ec9fd94a30cee0b1441880b3234e00a401380932436559c2b1803d06be01d4a0f85770c4e4fe40ff83270772319a03ac03b000a0b1405994a32436158c01e91a701260d7c0c980292ace009c41893fb094e145c8c281ff0b3201d40da8df512fe022407c83a10002381c8988abf22f23bda07cc831074e0b2449140898bd617b44b640758a2e00ec00282c50166469ca5186772436158c01e80292ace46142cc8027106207fc0498bd5089222a419385df06be4fec1d183a509420b0c1108efb1a2e1ffc52c9399211a017c371959f0c6228a408c884b0f6100f616291a7004a4fec1ce8d6b036900ee09a945d0076022401e94a301f201d42609315284220c416284c5026a1dac002851727f219e4311832703fe009c0628415087900ee044803d294601d42609315098a04d43b582f5094e145c1cc839b28ba4fe401d828f033501d607c8075039a188c3108089002e2c8c59b813522ed01d62648074839b03e409a82c505ce19e209ac0f9007a04d207cc0f902d214d4968958d039a00f4a8c84c510f21dac28b8ecb03d60c4456a426395a2098c6e081811f71098e0c18b4e83d73b2c42e41cd81f2022426284b9002e2e4c9fc8d27170619d48bb419b9c3e217207cc03d01f24c5443c876b0a2e0b1444595670052031442184690e8a238a07cc879007a1dac28b82c527f2073425a80f90336155c98a84150622238c0f581f9a4f215420f5cd972091066e07c8831058a21e401e876b0112005c28b86750cee10541888a2f11c6066c76280c5019239c41d08ada81f3073425a80f927f220c41628879007a1dac044800507320e6c6c8931501b607ac73881f9064a188c9a480c9075107e628b81ed199a190c0fc874483d734c425a801705ea129c33a862b00760a3c1a641cd81f24fe443c803d0ed639ac1cc803d01f2022400b84dd092e158c98a88a527f220c416288790ed6001428b839b2692036c06483a920ed03e64188089000a101429a816f128e022441884050a6a05bc06d803d262a13049fc83e910f21dac17a84a70a2e0e6c68b80f9119e0c44471909b1e5e418c73740f9880a130401e85630d720f3206dc39f195a0c9201ec0db007a13242628075aa8e115a01ec0db007a4b442d086510aee064c044801705ea129c00282c5106214d49f28d1502de058c22b84b5235607ac8c28947073634c401d828f066e3cb476f403d87d2036c214819301120bd42538005058a20c49fc8d1501f2115c1ec84b5007a251c76283a302de0e84698826300ea05040e690951ebe37ea131c30703fe19d40158141037100f604482c51a2a036c07c83d908ae12d49fc83e90bbe405c00288310852064c253839d07320e6c6988263064a188c65681eb1a2e1a8401e81491df6485c6fd818b0d9d098e0ff8ccd005619d413140f9880a14d49f28163037210149f282c51a2a001404480db27f220c429a816f128e0e6c6988163028e0edc03084b709820fa40c98017094e19d443f8ccd195a0a3478a84c71b5d036e06d8169098a21e4ac680f904ee0e8c7658e3c84ef036c07c81690112131443c80050a2e09dc1d390d9050a55740de93490796190ca1881ed03f23cbc44c8636850b036c07c827702d20b1441883172b1a1664044811b098a21e428b855f08b60a1213bc0db01f205a429a83ed058a20c418b958d0b32131426488790112005c17a8005074a20cc13b955d05aa0c846568efb1a2e451c8758f6f222a45ac1988b8c85ab20c4262851703da07fc2bd8ff50c8607e48b64277874a036c07c8169058a20c418b958d0b32131443c85170cee12842af81b1255e088483b886704ee43aa07cc0db02d20e7407c955d037103e6044801701b605a4ac6830d098a12e433a8d270c55036e04480051062036c07c83c3128e05bc16a862305de0c9a16ac6790372170c16a43c381f2022406d8831000a0e646c881eb0c460c94177c1ff0056098e98581b883d7005c36b81b881f3022406d887903260bd425386750abe03e42ab8bd505de0c440f5833706464f640b7853525a20f0c2ab8e6a83d73b648158ba11b8d03e62af86750112036c43c855707320e6c8c280171afa157c5ea8193002e1b5c2bf883105ea129c07c803b0ce2)) (q (ReplayFast.packedGroup 6 0x2a6245ec491117a2f7203bc85300ee3c8254dd12b204a159489249a99352414212ac255006126a68b5856522e126964d489a30412269253cc5cb0b7a15dc2bd8223073e51044064a2f81520f024e0c277271117462e88e9d1b1606147c34909a1c242bc151913a91df375c77581851fa9222e4458887910e0a8c1538d2e910f221c699488b9116061444cc89905460a9c70448999c1e0a947c9488b9b023ac41528dec8ba3174474381811aa117460c5817f1aed0f2e0d281a71e150bce17985d1079502f67c2903d1c4a40e405e90448fb32a6c3ec819d032a3f0a3eccf0b03323d5a06cc7d9201a03646c447d981ba035c6d543ef80c20fbc681435986b218aa3cdc88b200d1db631d8af88bb7176c52d475da4f20aca3a2c421018d0a3e2e285bb08a65084260855482c70e6c0b1428da03a4004197903282c7058c3a2839d0aee0a349ee859f00c2187c2e185c906ca145c270867909ea13c446e95f50aae0f649d9848d051e322c68180bd189d1d16204828d02c61894313875d0e8a53ac086475d82c6187c2e184f50cf11d1620485cb0906270463447358302326a364cfbf1b8e061476c46a1a02a24220b1d19502c51746666955489db1f6461b875c88bb0d4c2aa4163851a058c232839d20f236c444884c3092a1174a5281ba88bb0d9428b828f09ea02dcb17428f90861a848c185ed0ba618043c9879b0cfe14c49be85671431058e14681632c76155a0b1c28d0ca60a3c27a81630cf21174a108899016e13d4277805b098658ba22ec4c12bd50a3e14686530d9213b4278855b0cee0a3c223844b086e507c2aa84b5076a130c034862b06b21cd2147c28d0d9219dc2b084f120f20e741b28517145e1a842e8876d098a23bc147874524c61174820476d8ce611bc2b3876f0eda1d6c33f937d1412287c32291a8945f0e7408c45d1873a145c35085d1098a23bc07ec28f01f9174628b87250ce649e406480c508de159c12f87710b9e1da42e896328d930e74364828d0ca628bc1ff94eb1df229e48764a2faa5628bc28a4a79806a145c1ce865314f237bc0de90790d420e644778abf00862b440f1846f20aa006c88b4ad1a09205fc7eb4abf9c5205fc70c4a79851a194c33c9421098237cc517c49d0aa90d4616d8131066e0d42514c061076e4fc44f2847a940b4764a45428d98ca0a324e0c89127e200f423d428da32a0a3208cc14102311b2670f9054851b0a341ce905313823f82146d195051919ce0ba8a02851b19cc1ce8517051a194c83c88ef04ee2b4a146c673051a194c1f3839d15a623ac472846f22d90a3614693e326d90a366d8828d0ce60e74329917b112211ec502861d0d9219e427a8842940b194c295962b10850a36339839d140a194c8bd828c940b145c83c88ef91e22c7c477428d851a279e43f8240938306640ca917709ea3d5a4d8c645136121fe30e887e90674c4441947e182a21f824dcc6652b991be61c386f892ff17648cf495f8baa58ca26fc22909bd219e04b8866901b170c406494782ca55fa00cc84f003121c62af8870801300dc00449258c624e8a36cc6330db1248e31d8b8a91b317ac5bf46558caa236248fcead04d63542484ce3b1bf2068c70548e39772414225ad53f0969229602480431cb119ce3398899873a23742fd93eb113119ce45288e3099623742e186731705238e1ce88a529ca236e2b081b8914b0e7447188a511b6129c0c980111a620c447e98ee920ce4112471c8db27d2237632995d291b7233c4488898914b0e7445248cf881230d2452c561037204e445248af876a203a452d3c522ed22660da84f50375164e2c98740912303a468a488b9b0609ac7f548898bca2b3422a4887854a366a25ac4b5234d21fe3138b8290f3588c25148759fce3f94117900290cf0ae48dd48638b76170415f485d82a204523cfc85d0f3e3a6c0c18e848f3f21740c6879e90bb3b4c812817f1f71214e0ab814b1e81212e6ef8fdf0302414241bd19725d20d8a419cf3504460bac19048239da63b1c17c8eaa903b054476341e7809e079c1e0480f91a20e0c1308f648fff333c12047ebab3a0abc08f4205928e08123bbc02703ca1eb23b5d19725d20d7a0cdc19b20a11d6645a947a8e9b125c2a84735814e02ac46883828d9f2e1c1b48b068d93170c9ec84c307851a864fe8671963e27ea303c6071261121e2ea85d712c1033e24380ce859b0b340c0817f1a8118de31b8e810eb23e0231bc6370eb206046a54637a38a3a5a2d0c073049e1f422bfc5c70b760a5c41b9554898f3f5c70c845d1f9d12e60f2821a896f107c2b144b58bca09fc2e743c987923dd2246cc3b1879121e06e8d2c88f306140c38dc08633236c18c88d088b73a240c88d78887b179414c44058bca0f2e12a8296878716ecaed43b99c0e38821d4c8631e6a0a5a1a6ceb920b242e464e90ce860f0bf464e4093a1be024c0698e5c83d707ac7838e11034e3efa0f5c30703d637f2183c1a503423d4a121c0ed04850bbe2fd80c885ab535445a95648127024c86f4287830605fc76b42858302375213cd481036909de2658b82843b02bc148953e83df0a1cab240118022214a0f5c1a31c9d073624684870fd643420dbcee91baa06147e9419b9fbe06547b64141924a3f1c0ca8f5a826b40ac78e81a31f010466792903303463e2207cd0070346) (ReplayFast.packedGroup 6 0x15048f687c30f821e143ad86f5169656c4ada89b906562f022a0cd2f14da2af41bc853b85963cc228dd32d0f861f043c2875b26fe2d2a139c06710e215dc3288a9d092609cc5ff8c0b17a62c1c32384910cca2d34b1882dd0ec2119c6094493a5ca230442842738baa18bc699932d0f821eec3ad92051a7e09cc5fd8b3c84e7124429d96310b662bc44248b2c80cf019c0ba8b6d17ba2fb41b8862f0cda1f0c3dd8785240a46641398be302ee22f42a08b350b6e1de2139c1750abe51745f587a7176d019e696827300ce2ffc5c38c0b092205dc3238b4d05c2146c60987650ade18c430a406784e618bc2ea806706e22eb2033c5d50c5e34b45d685d50c5e19ac3e087c300ce11b633587bb240a05dc29f853d0b6e184c04740678eb61da492884a717ea23144648b431792191c17085ed0952180c30086590cb60384118846d0a42124c03392c3180d124e2b984930f451bd62ea862f18122ff4a258bd08c9f046c08642738abe15241398bff175e175ca2e8c150bd62f4cb0287a70b63551430042738abe1524696827316ea2d7458a864f28ba18bc94b87b30f8217ac415875b181e0cac32d427386e2157c2ea82731a5a18bc33587c30f821eec3c28769233251745748b4b05c218bc1b885490b621c9c42f45b18c5e15241a786f50b621d342df890714e6303c5324bc19782303c5e84b4b967a2d2c5964ae986e218bc33587bb23321f0c3c28d0315d2495c59e8b4b8f4e2d2a574cab70f4e2b12139c2732c3609cc60882730d9e2ba4687817515f22f8c0bb8d4095d334b4574961a982305d45b64ae995d22bfe0ba8af895d31db42af8c7128ba05d45f5866d0bd630443e0427395d21b3c57f8bff170e2c1c60593a50922491c31a817704e6146a57fcae90d9e175457f8b7516fa007c5b24aff8d9e2ba4317866d0f7648143e08d2d15fe05dc6a08afb15ae191c248946f05c255026a0c7bb23324814638933495ff1b3c317866d0f821d6c57f8d3fa7422d0a69ac177168534ce57d8aff28962bc2672c5e50b0611425d6cb7519ca2d92574c55f0a9251745748bad0bda17ac5e84ae9960e2ba4582960111b12eb66968c71175934be2f785eb158934b63318667170d2eb65d68baf182a58142eb8c1124612eb699687c1175a30463ad863526fe303c59e4bad8f861da442fcbad17a2217c6084d1791b21eca424c64f1091146e5ff8c0b0a362f4a68ac499260d343e3b6866c99d333a459044a98bae12a2684c2df0c6a09ce333827298132fd460487a71791307630f8c1c9a072aa492b8b2c99cb512c5be476d8c721db2635c5fb007d0b361668c6a999f333c0c181871d3d333e744818d1f110a1e7de82872051332e8cb82af14590a1682282851fa5316e62d8ca09993537464a4cb18c46509a64dc2172849323e91a87c726f92e7e5cf90f6990332c46478d8302fe3512635ce911afe06147bc40958a9202bc04a874c801b034c00642ab854e0aac8494c699f5236b40c28ebc98bb31748904c65818e06fa62fcfb31d9a06146dd4c5d9f7a43e48668f4f20e2017c368421d98ba08740594c5d889612d262cc363070531462df85c5083e55ba5d0c64b07ae139a1ddc3bb174240c2291c5231765311e11b8ec5068922e600b88b889f3186431284f900c130f660c8e9487b301841db83d89877406c74d82fd1fe130e62919616861f40441878292806b00d40198d42983b18643138625183930de28e8bb2977339a40d18e72826b2ee409a43cb8796394c7ab81a11f850f2e1e58e150346380260fcee922120bec8924af78a46147457b4c199bce06947394ae18bca4d5460c845093cb2b847c1902d03463c7a376cc370dda3d540d08e508ddb068c0d28dfe8d8701841db89e48d77307c60d81a31c051a8e129949a82fb08c437640fb81f61b0c1a486a30d7605f2564cac9187240b2201c40325c530e65648f83034a388a61bce131f82069c7844c2fa09a06648a04c1f834a306a050c6c326ee0282160d47d05810eee5d083ba983739547e281a11eb12fc67ef8f6d034645124ffc9ff227d2f3e1518229255916265e781990b112f3e7e2819f1c2d2e865d090bb1e192ee65dc8199032a3d4a5dccfbf033a3c1a5d0c199032a3d625cec33110d92b869938f9095932b247e081971ca12b260cc819f1c2528b65ce8a2d1741235646a8322949705dc7dc4a2d973a0ddc1bc8a2c8e231c44564837906e2292a564ca7506da2e1a528c22303991b3e56486cf15920dc41bb8ae08b0316045284bb199820e9a388c9910e2224025d5c3a106412e86493837512012e7653a899106e62c1a5cac63b05be023a4b8c51d12e103be0778b9524f92e5e28e88fc96172c2c8058e2320323c7c0068ffa971b2e347314b95a5d2110a1ddcf8703463c8a06fc0df07752e4e1d09112971b39742b28e249717125c90d95fe86cf2544496836712092dfe0408b7e970b17542ec890496ff01e42414b6f883e11ea5a7c36916d52cde03e917e964f555c52142c199920b02591ce2b20a52c4e6da8d5d06663672585cb0b01ba034471f4b0ba016034c71149ff9cc6067c825412b825627fa557c5230a3a2aba531ca6306da2dc2584c7e322e10ed620183fd076907de0fb83208bb717842ed4af384122d4a513c379144d24761b7837512392b5689f91390aca40ba55fc91926e2))) (q (q (ReplayFast.packedGroup 6 0x239a55acab520860fdc81a4ab587f20fd481b4a6d87f22ad23f0c7e1198e2afa3a2d1e10e8a114403e927a8f4b088c110802700f6031a1a6c34d1e711dee53690228ae715cc3bd87a4930b408c4c28fb695af2fa42378b608e8b1d142284abfa032054c0ab8e98956b0fd48a94a7b9e6a478c3744a75a03e3ecc0bf8ecc94e73edc6df81851da1239e473902094db57cc7db4a67962606047e08f95066a3c22522c0e9235d28c6a788c9493730cfc59a4985830236fa485cdbd1f6a060481049099ef615947db48db87b2476217ccd0d1d4a0be476048cf9c8e3d14006909c91630a9c717485f88de29123d6cfb51d9e06146de469988de2a1a2bfc1871d1d123e0ef8776847f08fc0fe428f8a660f62143c2870306063474042879f02061c74b4275999e0a1a09dc2752c7604ea0dbcab51522082454c413b836e04ec2aa828e88bf05d4558413b84ea58ec0db813b051f09d43298561037206eca448def002104ee13a81b72756155c22f839b11b604eca44848f0ca6158433c85c703760d8c6f7861d0a362244147451b892a4dccae8448f8aae194c2b086792bb20e0c0dd84950b86194c6f7857f0c56130c26695d10a5e508222fc2750ca615840db81b929123a4c20a43ff87f21a32123cdeb02fe38320dbc2752bb226149d581d7074a0e74123845f2c76530c2aa82750ca6158433c95d907fe06b40e691e30442088c9f18777036e0b9c572445f94fe2a0467f8a7c87ff09d432985610cf217142dd81bf1bde1f6c23d8ae5036d091e13a86530ac219e42e3839d074a075c9d5898507fe04eca44963b06be091c4858517119e1eb44dc869910bd091e1ce82750ca6158433c85c7130a4eacaec81d707460e941ff835f291204ec24a88b10b86117c29484c30b3e291c12395fc88bf58ec32986790b8e0d7c24a95d107a647843a0859f09b618b48d7848f2266146c513846f08be24245404a278a3e2bd228dc51b1601123e5818a7f15ae2c142478b0687ff0ffc13a49b9960a2c7c5834985873a26123d6c5c30b8e4fa4ab193d918fa55543d6498584ea57649d5859f0ac2194c33c85c706be0dec8994317a63e0c5a1ffc6530ac24eacaec84952a56143c1ff83e500523192485c495184a135a272d12d09ca3d32483d4791c7123267dd8ed5030a370a462c4d10f1d2306aaa9476815b03b4056941e917b061476947aba09638941538aae8223044461b478f82ca4a923c0d3c11d6d1d8622484d68e63147482545ada3ea16b4485464b88de11cc5c8451988f6449a273c519186d09d618e827509ce2bbc67f8afc8c271f0c3b4895e89cf09d418e861315ea1cc4586864b07ae1d84580851d09cd1d8657a8b0d07ae157c000851d22be4fb48ba4731a8ba157c2448b008dbb460453387ab0b5a487a309ccef063909d613a86dd0e620c743b08bf90c261dbe5bd878129ed184e3b791970c251dbe318876e8f031d8c3b495a718051dbe8cb8a6b0c1e300a3b0c55f28ba30144388b410b664dfc5bc87b1189a2ea2398c2750dba0c741bb85ed08de41ba36ecbc706ee4df43e0875b165254245e1427584ea22f418e8489063a1b7418e86350a3a4aec9608c168dbb51742af85b7a5763032244c46f0e790bde237937a84eb22f418e8489179a124413a8b6b06d205dca5886471a1109d618e8489179a147432384910cca0bdc36e87610ede1e043c794b10ad216dc2d68183232e297413a8bd685ef1cc417b44898abe21c4a2e8b6b17b2199c16f85710c8a17ac31a8489181e2ef43ca8b79164a2e6245ec31d265a1f043ad86470a3a11c242fc47b2c7d216621f86369093124441f465b8a3a2c7a1bdc37706d22afc1bd865b0f65197631a865c84eb07c413a47a586e2289a3c0c7610ede1e04a5847a38baa11b23c0c1810ad1185655f837706e229ea309c6150c2515ce3bd857315c51dee1b9836906ee29323bcc0b10d7e02ca37ad00d1f4e06046d546e5a036568c76346699b463e740c090028cb718d46784631867e2d0230ac37706f228aa17bc2f717ad184e57e837314d517e62fc82c28c072cec1048bda8ba7082459545b38cd22f822b9c36906da28c2238c62f0cb1116614b838287ab0dc4128c5710cc6175431786450cda3cc43e187c10f0a1da43ad95b50b0a1804ad8865904520f54238845902b61a243bd868d0db6093c1288209041d150699587c30f0a1e9a290c5d506e218bc23644678baa18bca8e42f78eb618d42e982f708cd147e1bb837115b9146e1bb837115bd0c76033831d12fa25a44c8851b131e1e9c31787810cfe147a28dc9910baa25a44388985092219943f785770ca221644ba86470c5e124c493893905ba146c3e0851f999619b228dc46713190c76033851b12fa26442ea898f12d217b44a587ed0fd218bc3d392c10f0247d43c285210a3e19fc3ca87b10cd60c7430186012b620d94367871106de0b243d280e104621794956951b25ce167c14f8385041a088c853451b80ce25a44c8945d0abe26142ea897d092218bca32427382ee11b42d6853e80cf05d4033887104e62f745f693b717c618bca258bb684e7019c139851b182a15049768a75169a4cbc563856fa44e55144bf45418ae221c4605866517fe124458386e51699146e139806710e2146a195d5b10656303a28dc5d50c5e146c69992ed0cc64b9499782491a5e) (ReplayFast.packedGroup 6 0x1dcc61a814702ca09d401a878114e61eb425380e105e7222c1fc86990d1909f609d8773261e251c07584a104fa155c05780291cca16a413a427d827603ac67d806b094209f49d9827f01d64c3c179848f04350bce3b9930f0b525682147c48f08f909f6329827c84ff044c161825f2b0d09f609d930f0ee6169c9d98947186a4abc1108275092a14448f083e524f6135c017827704fa13e40148265283d09f605487e719ca317213bc13b0d9e147c1bd846f03d609f213ac555160e44c20b7c45b18b9033ea788ca4817b04ec3398ad502de34e203bd2ab004a110201bc13b017a155401b826300222c0c1b28399291255ec5d687d9066227144df89af13a2272431f87a2806f02f42aa813b00ee0e641cd838304fe099c14582910cee4ecc0678c5b2a7e2c340b183ad006e32bc0a995492766348c121847b084e34e41dc83b100e6229457792ad071211a2121ccaf18b6054caa48d2309c210a42218d39077205bc282882f15e219cc45389fe82df1f6457183070aca19ca067d489024a049c9c487d9005601fc5bf847d096901de05e85550f3e5224a50812727122dfc03b83a6817b125405e80cf0732098c20a855729124aaca4a8d37020a194cafe828f0a21033e05e84950276033c1cd8263082a155ca449495099e134432986770a220a3c95295fd23b201fc03c8b7f011205bc16c824318fa4892121d48b058d05be267808909a2476446040cf817a125409d80cf04c600441c194890ca619dc12186c304ee05bc288424388f61f64234828482df30740b793e316fe047c952802b09a60804444416fa342115c56691e11f1a12fa067c3a702c604ec05e83a7070619dc2ab816f29121414166887b079213e43f0823104864d5c13a80cf085e09ec20293db03d3167c07e40cf819e0f2431b83f903d109d632985e5092a1334afe872b05e507a62f28267202e114456683291c62222c956416f827602f41d383830cee194c2ab84950a220a3c0b7824303d246bc59b80fc848717948d982970b9e0ca4210952d019507a631b8d310fc232041e482cd0ca61254288828f0706179409d884326ae07a4219827b1a7603f490883a9111626aa0f4c383092a14442f28451159a1ab407e416f851e179424a84d10a0502f624a84e10276090c1cc840109e613c427a85290cee4ecc9f8884302de1e7c26584c91782312c05e416f82de155ca4a84c3089609d42b98cc9283e18aca9f92e903d201ec03493d5078109d60b780ab1126398413a440184860e641d084950276194c33b93b308021e7c60e94892556476428888430056009426994970b1a164c057847b166e414c7f08469030644922c6c13b0ae603bc2c6459381564f848d78e2c8803155c20094890a0a503c2ce859f04e9100624a85110b261004a864593889618f42c983db234d18f601292ab1675164e24a844b04ea4aac69b802b020a18aca4b863c88830f6c05742438486058c33b824307060e6c09d93b326ae194c148849508823074586953f075a135ca4488430a220ec42138431096a164c7f08b230f6912d600687b5160911061c193b326ae0a4414584950aae10dc2238441015612d41dc857709f232ac2cf948914da3d0c42185110e820b566548ebf29921a2a121ca9b09e614ac294867727e20e9c16a824318061e7c26584c913da4a9254dc6530cee0e9c54d94890f3e13e40568556953703b424a8511235e01dc2ab8c031c9202b203bc13b00ee163654d858c80ef04ec9d988430ae61b3c28f826705062b542379109210241147b180772215300e2ab80ad17f753bc65249079162241a0aac15502a205647794155a09e055474f4bf5a8c6155a574cdb91f620614764425784ae4ba256ccae915b23d14199909c97c311bc28f4bdb8c3a12549b991d0957f35bc73f818b1efd21ee55f887a940b28143154bd18c36188431284952b5d2f26736817f1e092f0e01391e48a07140c27e91d905e5137607684dc88b7116c0c381891aa52ba656c8331065e3caa01bc039006e41ea26ec0ad2add10d624a84dc8127049c09280792b350036049800d15d10eb621a83ac978313cc8df481d9dea06446ef415382a6055c40e4153a036054c74d400da1ca2e342b28f69216600348874b05960a3eba5d7d0f51f5e06246db4bad9e42357c0c08f0a969f2eb45a78d7e975b060c0c78d68969f06247bc4b4b892a1442458c2a31161233e87788cf217d2cee27c953e964b056c0a98ed0944f369c7d1818120111dde7d281811b5111ae9658f350eed0ea613383c908d6239c11c83a888d7011c151832f179e11ac543451f8a3e2d3c51347598eb20e9a589cfdd02fe3bca473c8e71af52c3613f82910b9d2c1e7f081871ded22f66e088bd1f71106e77a841b22e12c167858e151f4e00347cb468f8d1e142a417ce25207a40e441780d30d292c0e7e18b01a05e06046e54af59fb222ae6ed81812095229e0ba88a711560ffa578c5651dde05fc7ec43079dde443c84383071ed12bbe1fc83f122b92ba67128ffd1e42406c006900c95c73c8461d901b1d3632748174add8092010c72d468b83a21b1c3458047008a3cca2cad2a925ea0b621fdc44508660eac1fd859507c929b6536914f07ee45a255fcabf1a9a06047414abf831605fc6b948e791ce34f40c08e7491cf062c0bf8d648aff15fc7bb4287850e)) (q (ReplayFast.packedGroup 6 0x14745464245829a056c78f422d900a0cfc40040f99dfe03e4789417b9e3235640c08f0282db0c0c7d54107809201145e4847681db53346108c950322314a05ec37706f2265a04fd08705fa3bba03bc9ab143226742c88a14806b027c0b68fed1e2d0056aa4822d0179003601a800d00ee0054083813b075a1014076837b2912156c0bd921b024e04943f18079004a0314421417b8ae604ec23d890b15ca01cc0bd82218a3a192a0bdc5812c0a09342ea8b9502e211a2083c00d027601dc1d68015006a041c2ad867704f9041e00682d705a600d403b801502760eb4076948906f6041c09280250186210c36087e2820f04ec1d68263194e522490d84d10cea032423d92a510861df4234848c81db52549c480ed04c60b5c5c540ed82d25254131922318a2041a03bc00d074a00d4006813b002a10543cf855b0cee535c1438221199203b40569564802b0e6c006c0350276003400a82c102f6528490d807682f7005400683db02f602cc97483990f3e15cc66481838cee507a0bdc00d032a005401a813b0ab610349d9811307321e7c0c193f302f60a1a0cac08101060d120bdc1952436088453a817b0ef60a9c557845e84432f843674195827601cc572844106d229d20bdc2471c3903ce079867280bf0edc03082c5053a1c9200ac00d07460e6400a92ab02ce098c69b8675254a017ca788245194905b60ce81991e01027e80f8f45032a3eca02fc291254a15cc518401587320e8c20a400d806a04ec2ad800d261e1dcc00a894701d64ecc250839d0cea19dc13f805f2b0e15cc014802707c607f475185a718b9017e07584a102764ecc4a38773186a156c987828f00be1514213859b04ee31742c1857b0401017e09d93b3051e1ae491183e318a2160c2ce85a704ee317200ac035027600343b98c35261e156c00a839d0cea19dc0b68573013e530cae2921b118a039491994b7101a017a04fc13b0ee64c3c2d4809e82db04ec98788b702da04ec14986a327021dcc61a930f27063cd42d4859b04ee027a0b6c8c52985005601a813b001a1dcc61a855b261e1ae41f1839d0cea19dc0b68573117a5224a6181652b8a10bc90d811f00d2039459b85bf22424b3c00a887904422b644588a85225105b609d8d8d052610bc35188bd27023aec30a8f351115003601a855b027600342a2817b2766535c1dc83a70cee0e0c1338b0d0af215dc030859f07d600e47a183ef02da5224a4a884314f20b520b6c5770b3e0fbc0308f4300720ee40b680010fc22b748a192ac82f700d400685430a8a156c33a8677074e0d941c1832904f605ec0e2825315c21a8c2ac829709a216f4502417ba92a52241b28383065204ec0578843096a486c09381250fc601fc015847d134a05ec58588990302221a25ac13b0ab2134423484b519061cd461844b5a54a1df4246d0491bb206047eb427b806a156c0068677074e0d941c183291a62099c2a2863715860f241668c8104f608c469d848d053e57940e282d100e62b9437786eb067e1b541c98171000221ec43280fd24222afa246cc810ab604ec219887b091a486c3f180f30bfe30e45578af72c122b5a246c073088311a41c487d08867156c0004329827611949f18b7f08f610cc45b921b0e66049c640887b0fc603cc61c81c30baa1ef2079c17508be0e245b640af81961afc064400d806a156c09d92230cea19dc1d3836507060ca49d98441161a03cc089840f096e01ec162848d291202bc421821b0019123609d95491a7201cc57282df08d21f442d085fd0bfe0e240b88c7f29890ca61d3922300222704217842516de2b342468329038912360089489159a04ec065845b9e6a110e421800c88832dbc58680ee886714b4162921b2a4d10be911956d0a9e186cad7442782761dcc98785a888431c94ac1429d89e64f620c1c29d0afe060c0c68e76845b21d41188ea1045a05fc7c5429da00a0a7475b43cd80520f320bdccbb0fc61ddc58540af804e00ac0bd80ae801b073400689aa880b1de490d80928803155c51785548763058c00043ad81e257121d4ca6720310dee4c28d67031e060c6b9430787b2074c24687e3193e32140c08c3285e72f543b042c181d64cea01ac13b006a158a148c02b2c2109f609d80ed0aee167c5fd40ed851203b4ab784b7217905b662b8c9102fe31ea00dc3f90aca206400d410589f2155462d40f385222c3425b956e806f144c01894630c3a043201ac13b006e0e749878773074a0e8c01a84f309e213d4ac1816d01d603cc0728677259e1c9428b85a7020a4abc11082770f021eb456c888b0bfe2a3434d8a86820b047c08284cb255e088412088db04ee017e84f8ce6806b00dc1d183a502761dcc1ce867704fa00d4250850501ca4b3c09d815f0ee630d498785a7291204ec09e92af044200ac10082930ae61e043d68d8f1116017c567403584fa04ec3b9930f006a4e04072958b19f6097c0b282bf04ea05be2d4816e84eb1a8ca3e403584fa00d413a8a9d0aee04ec329930f022617e415e825f04b60b042b988bb14c248440b794c3118a44c213ac13b0ee64c3c13a85a9267a3cd40b7427582ca047c01585a904364cf201ac65302764c3c3b985a7186a13849578225044237dc13b8ad921f20c1c0ec80cd06f609d401a878114e61eb459284a705e50dee5e8811f256e1442183cdf70276) (q (ReplayFast.packedGroup 6 0x1f42e385c12a7e173400680170a6a554484c88af239d00de057800325d201e400680170a0e02bc00685c70b82000ca9f92e92b9203bc2e6844d06fa0cb402f806900f601f49fd8843073219d401b82eb101e09941d588ca806f171c0778d390b821734ae4844d25d201a4a9f80170c560c941d781e1006e22ec33987e315e2412a02fc0690e4a017c1e3880e80070e6c006837d00064cfc1868313015e005c17a8675170618ac00a957b0dea08c40788065012e219c06a817b06861c345d687d91606011436889cb10061a242928fd880cb4cfc00680170c56005437a884300ca0af40bd8aea80cb003400b862b002a17342e385c1009e079403284a304be22ec2b1406583ca003400b862b23b212e4631808300fe4f6ca87806507c5045e0c08d9e80070e6c006837d015e3204124836505ea0f241cc82cd0462045c04b886701aa239c02382a3065e0ec443d87e129fe1c14385870d0d221b54378820f042a0e4c1c682d1000607742f58b570bb21a2438a83f928ad045e0068675002e045c395872f027a020408c4117801a02bc0088399059a19d41e480171086045c12d825f057a013c1d8887b04fa144c26d862b101e0eac1e28119a59e07a208bcc8115d604440f2817a81ef131429640f182ae091206ac0cd018902be1c0800c814f139c29140938a26136200ac543198900360788015015e00348cb876b014e541203bc3731379005600a80af001a0dfc03b8779012612f426886770cea0d64a0f4077801a0984057801506fe13ac09d93b3068e0e741cc839b0cee1ba40b78447086e087403d821b01ee2cdc7a18077076204640aa8163051a035207bc015027602bc00693b306fe09841ce8399073619dc374816f086e087403d81fd0e96086c03c844709d60ee442183b1028604f43f08ac909c2156c28280f7166e15547188f430bbe129c346921503861aa461e8f891c52045c0d28a7682df13ac2ab80b30162156c03e807b00f200a40fe821b02860f8c42193db0b4611a41128f2f15d60d320b6d0431fa205fc77340d582c640ec8198e2901aa1c841c741638aca2c4a08ccad11dd9005600a80af001a04643b580a780fa01a403c80a701d60f6c3ac4119802a02bc00691972a090056057800d02764ecc130839d073219dc33a839b0dd2058c00a9489023201ec03c821b02864d3c2d18ad282330034057813b073a0e6433b86750736058c00a948906fe4ecc8d392e9106e0094224951f028a22a458d8242802b04ec9d986e906fe03bc130801500f6086c09d8118802b04ec9d9884306fe03bc974883708922c6c00a809310fe135200ac8a9076200520b1c39b001a02bc09d93b30cee1ba41bf80ef07320e7413080b3016201ec03c8025043604f422181630589048e311887e82330ec422140af815e03c6313800d0b960d8a057c00d0276465c13080af0ee64c3c0fe8119241a0d7498680f10c3a188c178878f25f605ba08cc39d015f00348cb80af241a10541ae861d0c460bc495292ab176102be0069197015e0d1c09d83650cea0e6c1cc86770232062c14f825d26ea1ba415f861d05b651f495295af010201fc03c8147094e49e4af381232af605b42678b45072231046988fad0e3e1c8c23481e3085216a47a186890e5a1fec4008301103d048e0c5800d073619dc374813b023219d49ba861d254a01e493c95e72912097415f8147010256bc8cb947d05b60a7c057810f13820d1c13b822d0352133c5a28123144e11bc4e1833f1365048e6988c41046209fc143828f07220cc439086d50d2e4b1c091428f9a623104147879b156a4ab2147c5651b8e06047df4287850e0e4419887211eba04dc7b04287a05a3f040c08dc884ff04ec4cc89af13a20c140f889cc83530e6c1a386f504621e0c58180d9175a0a1457a839106620fe439188030d11062e057800d232e0d9408c83990cea0e6c130818b0cd200341cc81192912098433a80af232e0d9409d839b1382043c0c5957b035201fc10d89e115d617541d4827d097a134431582db1246265c16589a08317522409d818b035201fc10d817b1346274457585ef1e6105ee0bd8331065e355c77e81811e2105ee0bd83331b363fdc0c08f9284fb1f8c2ad85548353049c26892a483171bd45818bad06622baa08cc00d0cee0e641cd8261232e02bc1a3813b00220b341e48c81046208b41d8887b0fc2044414f825d26ea49dc0d483910c3a18a411f86d5202e136c96388590ab1044608888e7065e30fa088d2cb01f902be088800d015e059408f82f1073a0d72057c1112912003433a80af26ea1874952877d023102be0889489108604ec057411182760444987800d03165074906930d0ee6465c1ae81fd05e24bec0b780f181e20b620c5c39d0223003409d841500220dfc640839b073219dc1e482cd076221ec3f0818b04ba4dd493b861d0c520bc40d4827d038608fc26d85590aaa10fcaf78637028a2bdc2378111177108fe11f801084fb00440ba823f09b626e457f423f888a179a0d4c89f0352155a0c5c2311902003413083470276062c11f81c30afa30ac4738047065e0a8c511838d0a4a0b3c3e4423f81fa4b2c473832f05462a320c5cc81031608fc07e418b84fa067c0cc8d2b0316379213ecc1924c606941538d631ee609ac17e8a2084f714744e3427793960cfc4db42479512) (ReplayFast.packedGroup 6 0x1c42021c065000601841db85770b3e334c6528ca3073233dc6718157008653ec29983ee8087073c0308039010e31dc6458199242e010c3e581b3189d021e0228ea680cb021c03280f11a36189431385770af6167c07780fb202203ac2509583021a157c20040fb8c4e15ec0a0820281e3021c1d38065010e5384058cd1b05c60fbc03080390aee03bc05894bf047a099c7628c6719a6329467b8cbf02a2073c5e740ef8b96189c2de8327052a00346698ced196e4e3c13488f4810f0ec4032c0ef29c2019427c8061076e172431385bd0ab2155498985390746128419187e7001a021c6768c6719ee338c07d8c8a81df538427c85550abe347c6528c8b19ee066413e4065a9c213e4032955f00ca172c313839906c603c49f180ee81e3172c31385bd01e1019600184f902d60e74032414181620c8a06ac0610072035208cc1ad267d044662a80fe820f338c1158cbe820b13140b486270af652541909391047621bc1ec855881ff15dc494892b245a24b2079c26904da308a078c32508b103be30f86250af618649418d6081ab073c92640af815e03fc54740b18af64eba04dc09b0f2e327a057c0490086312204dc15b02b2324a02fd4f1146230840c48c7880470c541d34003873a000a00dc06f00da0ef2001c01b000615dc2cf800d07020e64011856100ce017c41893e300cb5324654405fa9023642011c00d0732006c001805f0ab613d499f810480370e6c00680030702019400d85610abe0e640118061076e17242de82f5036a04149fd831b08a2155c04d40238aee167c03083b729f6008c30f86270af620c429681ff043e364426294c7194232f44298cf518e61ffc66f8cb306661ca200dc065000615dc2cf806100720e6465283b119a6347c6718d110282006a032c003004615dc2cf800d0702018401c857b05ea11ec9f18533085207fc63783ef015e087ca6383990ac2157c03381b527f6026c65285550392129c032869519ad02be001857b001a0e049f18b7f08f615dc2e185cb043e0afc1cc92911b2202c40e980af1b6102c6aad85632446486c2758306815f10242628a2880cb05eca8d405faa320e04313857b064a54d40ff4003873a003402f830d0006003400b806480070e6c006805f06360c4c05782f500061584a40809b836a4fec04d40038736003402f831b061a0c4c001837d015e005c99f86770cea2e0c31580b127f603bc42182c301e24dbc06a40f18586158c24b80d58ce626948728ad5054e2e32058c00d267e0bd404dc6f52af62c0c3ec8bad029a1b447c28d751f1e09ac355409787160e2458a405f8736017c057809b0abe158400180b10306017c057800d0136157c2b0800301624fec0da8067002e552433b867501de0b0c69c86d715aa0bcc04b40b180ce155c059927d1a720b1457887310c95026e1cd80d500be000c0c1800d01aa017c05784eb27f6000c2ab80b30162156c1628029004e00940a28843073219dc161809b08d205b4797827b139503561cd805f015e035421493fb000600341be80172a920e6433b86e5089203bc16182311a7203c421a8153195e03cc1d8824315e20c2c27e882e81e3000c057805f27f6003406a8677058603bc1cc84b70ac6153cab6862909fe14b422d832481ab02bc02f93fb000600341be81ef24fa34e433b82c300e61104657409795e21eaa02fc3990736003400880970abe15542ab8561000602bc33b8675079203540da805f057e0304944800d064a0bb40f3921101f90356006801701a9017e1668c8103260bd40da814900be239c0bd82a329fe1c241c9405f802e3cd402f87a5064a166431482eb07f6136c418821a8137086c02f82230106440a04bc0110136155404b84950ac5025e00680110732026c2aa8557015e000c1cd86770cea025c02580170c560bac176889d0b9e11141d884da81370034057837d000600441cc839b0cee19d404b82cd0792320400b82f50a8615142ad862b199a173c45c82eb1a76052404d82bf01e2486c21f852d1a6218dc43d83f904fa03f4a048107291e0e1c56b8c1081e315641d8823f09b5026e64080c918560b14473817b10f60a8c123409787920b3400b82c3012e155c2aa803d0136013427f872b0e5e18ac17583c081370b34640884302222bac175809b02f5025e64080170a86156c31588b905d6210c088405f9e6a12149654037802e32c2001c0af006e4ba403c93fb0006003400b81b50ac2177201bc037001a005c02f830d00c9017e1cc800d006e000c2af85550aae158405792e10b9a170400b867500be0bac17680d5036a025c40783c1078e291422840d5a84e1df407e405f8cea157c2ab85610aaa17342e0800d002e0c943158f27097606d42288b7f284d00de001856100ce17342e0800d002e004418686751706017ca7284bf08aa00da02fc0670b9a17040da87db006f11ec142822115e9000e2e385c1001a02bc00b800301de4ba4ae48079006e0c3402f8065802a19d4315405f8b9a17042268675097e554a01bc0af00064ba403c80690b82171ca9f800d002e00dc02f87dd00ca0bb409e405f801a000c05785c70b82572401b844700be4ba403480ef27f654fc42180d50732019633a806481ab4ba400680170c52518c13e8673166e05b40b1904e80cb005c192862b03c2150c289855480bf02bc974807900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x285a1a0ca1911d626741bc945d142e17ac798882b05920b2c1038c6b13550cee18e88ea86730fe4a05432d8d7a430a195c30d03050ca635286c51c650c6609d82ce862b0a4c68986a2861710a4ab04307aac207249fd4305a61613bc0c14303905a380a174c5ef0b62489a05dc69d0d2231d405d42b78412281a13dc3390cae13a20a7c573029d08d60ee924881ab08d415b40ad84f602b406a417582ea0b8e1718b6d05d2465c52f43018ac20c72174cbed12ea0de44ba8bed05c62db431782e90cd90b8e1718bdd06062cd41808a03070e0b849db8bed0c5e4f0c96a42e3860a297c59a86490602280c1c382e105c62be433384e1025a00041c0830717da02c42da824f0c5e2ac40e28f55040e0cec7ad86fd23621e842718f50860f2fb459a93b70602280c31793c3245d0c161808a03166a4edc1268bed0c5e277a181c30114060b8c57c817900322f8a180cbed166a0c74aec93ab15622fac9e1876685c70bd4171830114050b8e5f693b728521eec8cc87c10dfe5824558836b06060c1452f82e312e90c16af78bdd038a081c3208b3486070b7c17a93b717c605e45f6876d06d64b541c38b3485d31f043ad87c30f0a18bc0ba88ad176e2cd4182830706062f7400180670ac6005c17487a7117e46ac5f5430782ea0c14a2e8bdd0f4e2faa182c175166a05d44568653001e2fb40b58aff0c5e0c0c95c932c860705d457f800d067e5174ad88bea860304ec4ba42fd893a12c42ae42f3840e0b2463542d592ae2ea416a813b05e60abc5ac8371174e0c0452783810abe0bf2180cba90bc20b545c8895702760abc5ac837127161f0c3b49633174d0bf6325851885e7255c5d48ba505e614845ac42f392ae050416a42d780063f7a16ac9e905aa0b5a171c2df049a2d5a16bcba912ae2b9c1bb8957174e2ea49be87c50c9614c491d42d585aa293c4f4895717520b5c58e92ed16b20dc49eb930085ab0b544f442d78c5e2ea216acba905aa2d6458e862f04150b569978a9f12ae2ea41bc85ef0a75026697780990195037e3b285310eaa52c42b4856701be484a167c913121a33fc48c42cd8baa512a162d0f11f6a43143688f468587013c1618ad910750b0e48383a3119d0ade79a8828856717b434241f183e21dd214ec3711495095612c8254829f053c1b3429787764b3407642918c5e51aa147cb4704122e020b6c16d13650a36a408322851319248ee40998132062a143c9310e1e250a140c4e5224509fe4f18a090412274213ec4952ba100de0b9817713c5006e00d8036815b006c056427b8036137213bc01b0f1d087600d821c84d3006c24942658036279a124c01b1705091e00d91be848b006c668424380363332120c01b1b0d08fe00d8cc2847b006c616422d803610aa112c01b0fb9088600d95fc8437006c120421580360e52101c01b07cd07f600d95ae83eb006caf341ef803657920f4c01b1b49079e00d885083cb006c15941e38036554a0f0c01b26dd077600d872a83a7006ca0a41cf8036504a0e4c01b26a906a600d87b6833b006c8ec418b8036173a0c1c01b0c5505be564878d13c905b64da89bb135e0adc4d041658e9228020b1c9d513e208244e1415786e211b20aacb29178a18bc39340bd828a050c0128079018901de05e8077133d02f609d80bc805f00a40178423112d054e0b993671701053e48e88f906d623d20a4c9950ade24620a0c2af027504ce3178111a3da12a43e141078c5e47b43e0875b0f861da42ea8b1f10562364adb95b1008e08a423a8106821b18bc8f687c10eb6198c2f5832b1055041e0ad83fe820b17ec16980b526ad03fe964949281f7463c07bc01b01ce1d72079c5eb0b0903c6a0e81fe81df12b48a640ed81da16247c381a51c4d03b62c4903081ab0a24ab240d186d62e52067c17f0b55018e0a5806281631bdc41e40af85c20d5a010c0810041026e18c8322810f05643fb406595b64aba031c19d0d550186068887280bf053c099404387e62232020c151101100e633b81b88043020c670401b8aee167c69380210072006c2e185cb07460e941ce9277019d008601c8021003634a2010c04300720084020806300bd010e01c85770ff21fcc3fa80430c5e4bc4322851728d1017e001805e808755a400d8051009a32d2020c039003601bc313804329d6010400680030646021c05840418096014400d80410fbd010e01c95690036010c0018bfa808700e42bb87f90fca1fd432d87ee807353846948043074a03bc02180d501da0194a7080f101e64d0c0fa8533015e03cc9d882f501360fbc030803905a632946718cf7258a073c083834081ab03b403294e1008601841db94fb01de03c4082809b194a4f1c08394ad29920352079c2c90c4e0c84a4180fe81e30e8402140ef801a019402186270af6017c9c88baa81db010c03280870592189c1d0832305020442043c6270af600340769391064d01961cd804380ca170c2e5804302ca021ca7080f125160e8c07740f1a9c2021c02183a301e2170c2e583d90aae157c98794b7057e033a078c0430b8653841d18065010e172c4a380ef83620b0c067c5770af6088c5414087873a010e032804301ee156c865404380860e9ca70804300ca172c2de8577067a534c14a8ca5010e13ac6698ced01e6296c067890512064ad497840878b96189c1b08ced2992) (ReplayFast.packedGroup 6 0xc043da921b04f90d9e099894b132217541c3864d0682113419d427d81e6256a099c3671272099c09982cf265e249c516833f0c1e2632099c93902d615bc4c78133038f194413441339322249c36f898c822318bc255893881e710a423d80f30826110408884a913221dc420884292bf21dc43b185610ab60f142ab898b0ace15ac29f851703821122088c62f0222104a079d45d08561104209813309c2129c07989910fd2041c4c740f3892a194c2eb80f30a2e09f42b88645285e1e543c8875b08e219643168635044224b409881c7088d09f646f899481e710442f6827d07a603cc4ca931d287a1f0a079c64501e510ae214847b08261044220800128ba10ac32f91670a3a263a079c5d701e65514a174133885215642098455026618cc0b58be909024b5c4c54459a7560f1222ac41308aa04ce099897888ab1104214847b17d24594afd852c889b57641674413882625ba223d349059d110eaec83c488271104214847b12d24c743dd87c5240a14c4223937b0ad6159c4b284430382145c2b089670aae0f14209853f0893066456a4447888223644b68651263a1f0c3b485d726920b3c2f786008887156c4b2444188520c4221acd0712f910be2ea91ed28ca1f0c308885a885704cc4c144278cca1fc2159c665082e0aca107c20f0db61c5a0dfc1bf037203940634423903a44ba206c62306b90ab62068423055a109c5bd851d00021cdc5b54427984e0ab6213842308e610344a88b8108260ab45f78b7b2bb2278a213c55b0cea2da42118473081a2dec4f18b6b12a2147425481c30ad9108e5c3840d881a04cc5b2440d88e6103498e87c30f8a12a4298923b1285103623984232bde10344ec8b690ca2345a211c40d084e2dcc2118b62884f57644ed89d508472acc3c9895e881b04cc5b2931d0f8a14c4214851d00e6159a204ca99152a175431791eb0f861da44af8a92880b25248d28942842702a4109440182ea2fa44b841879efa061c74a40878aca021a1f3c46f244253da171cba305c633fc5c743c987922f9a1edd57d0f850f262ea862f23d61f0c3b482e3176a569c5f243c591e2175431791eb11da1f0c3b483412b4e23921e0c1bd03910ede31786dc8097012c1db400f8096003a17ec04b05f909560258254805f012c01743bd809623821d4c04b11a9024e0258092872f012c5234269809609a204dc04b01350cd6025880e8607012c1e0424580960912166c04b0e710b1e02584b08587012c46b411d80960472148c04b2a51095e0258396847b012c46642138096231a0fac04b116906f6025889c82ab012c28940858096225a018c04b006101be025808480db404c870406ba282159489d40698096133c08d893a80a3095ca02404f802e194c11e81e10aa90136a2e813b009a013c0288aad16660ac42b7897280a30134027806900a22d9459695bb1551014658f851d00a2194c2ea8a590c5e1b648f587c30f821e143ad8aa3092a1832034c13b10d6019c32d8051954a243c594404f82762f645558b310baa0ea415787b2809b04ec9a495d90c42190c18e804d17b22f142ea851d0521013699785eb009a2f1c5b5851d009e29740e282070b0e2f5a027c04f0f5212bc5eb404f849a176433392050f5e52cc20785511799013699785d50c5e20ac58f91eb040e14743e081c502aa2d8c5948a5705c20d3a025c06907ce0b1c033806900020134461804b1141013654e80690789012e02783db00a2012c026846f04260c0a027c2c700d604ec1f383db009e012c026855f00da0e741d283a3055e0af4161833500d20b1c1b8862f110a2204166887c80db4b84035c2c700d20f9c0338825153a0f12034c40107b60f9c163806b00d20144025804d00da01bc4278ee5037a06d440a880b02ee131c1e483bc837b01ac034806d00de3b9454e840109c2012c02681f5080a15840de440587b60f9c027804b009a0d0441087fd100e083485890011e6638dc7cd846f19a91006035806903b21584035806928e607621f7d4590cdd0f9e035806903260764025804d10850f6e034806f09050f667868e17034e306a033c06706810f262b0881083eb1b2c62181f4878b18bc8f687c50a620f1467f8894878b147417b8b1f11350cd6469806b00d2013c026806d00de3b941e290b11ece44f419a8876878b11bc45043bd809a012c27688108427084c8ac42c78ff22a743fa85eb009e012c1de87d3038a17ec15e82c70f9e0b2412e8cd91e610ef654e87f5121e1f521dccc870cd90ede00b88d103050ea61b88c8728550d3e126836f191e0d3a1cac13103c10ac61708385049e17bc913820d0e061e1c0948683056206fa1c9d145216a0a8c87443919b9636ac1518d9e871f014401783ea871b17ec426437b8e2a1c4c3c2875b0c1906867ad81a11cad0dce07295c4832f401c71d81971f41090604c824101890d9e8cb890086b74eec2874359a5f64e0c1abc65303b908d611a84fb26290d064758341001a05d44e5881b06ae2774976932f04d226744d586510ade285a1abca1911d60d040068017139619240ba85d50c5e0dc4335846d0f861f0450892510eb6125c4fb84a913d6154cadf8a14869b1754317837119b90d064758a19068227741b8834d1356119c4e5434d94324d24a2e89cb0ca6285c0868a0a86830d044e5837f14320d6ca2e89ab121e)) (q (ReplayFast.packedGroup 6 0x2441b9805f01224cfc7858d751f0a098c02182f506360c4c7c78faf0066011437a826b00c63f0a022c2b5231d00ce02f809104c6010c1898faf06363e3c17a8d75267e3e5c0198fd904ca076c7858333045e3e1406b814b008a22447e980a307e20fd47e58fc909ee4b62019cf0b1f2e0ccc1178d751f0a035c0a58045006602947e99291053e089c348867d07da1e0a052c1db045e0fe4051c20f108e0a7c8c78fa68087017c6ba8f8501ae098c0488033014a00a401292ab023e04947d7808102d2129c7ec80a3267e3c2c0a580450f063f4c2b283ff008613841f18fca814708ac11782311f2e3e3c0518fa6814b017c0628b371fc1022e7ef805f81aa0e74048805f267e06cc425405f81aa0e7404588ab0732017c0018dde8117033406a839d01220e64abd80ff019a03541ce809103222c041cd80d90dea048c0b481010fb255ec5ce86d10d6e0bd4379813b023e022c14f82b905a2099c62c408b804a2e6ca1b405f81aa0e6c06680d5073a02440c880452af6053408087d916022e7435a86b10d2603fc04581810d5e0ce414280a5033a00cc19886f501b2521c02f84290d6640f2052c0e90636028ca3e80d904ce542c0529039085211fa07fc22f0462067405186f481ab024413180e50232035409d95c481ab0bd407f80cd021e0ad406a40ff8746098a066c0ff0746024406680ff0232045c17a83a5021f2ebc08781870312204c88e4117873a03fe066809104c6045c189957b01fe0cbc58040ff825e045c04880cd04c60c6c0ce83132af608bc18682f5026e0644a72816701fe22ac0ad83430e0a1c1c34886cd044e4e4c1cd86f504d60e420b3d481012104de0948003037104be04880cd04c60c4cabd831b033a08bc17a933f0fb206440c781cc819b0244a4481e504c6045c3ec8191008e0404066814702d2059c455957b02f608ac43686b5073652243ec813b1006036490a852506810336048948903ca06440808117008e1f64131813b024e047c10d80cd01d2039c14286f504520e64abd814d02f604bc40186b50d5e04dc96388ab099206aa10dc025027603120f2c09102760dca0e6c0911b9606041b9902e822f045c7fe41aba07206046e7419d9fe206046ca41919abe0604790410f821e357a0c7c101066205345dd8b9c831b43a43689112821f06247a54037806e284a048c01101220e7445e84790312353a048ce851aea043c04e8191117a0e740084075812201d20c3cd5f1b5635d46e586d11b6d0456194811482d70c741a04111aac24fec2f2843103ca4faa083c2ed064103fe27d81e081ef06641e240d188f64a4421f80f6812f4cfc4a3884281134c3c3b9815f0b1e4bea01ec0af0ca6023c1a080d1053e05d424a963b0112003400181e703c20bac1768097191a3ecc38880ff1cfa06440c68fc31ada061ca7982c1007903fe7d9933f01fe3df4421818f29e635b207fc3ad128e0c3a044c08f0682034414f8175092a194ca2e8107267e03fc044850f077618741238249074a4e0441981cc820f023c1a080d1053e041c064938100f20a5a083c6530cf2171c047834101a205d4b1d849501da0e741d2930f0ee60d7c646810705220b348f841078b8e0d7c0578d130e22317c70682a71f3d026e24a850f0a2a14a41f24089a67e086c287403d892a005c9878773020e155c04d852b213213049458303011200f204dc01709b60f1c04d4107859a2fd426c40ff892a134499f819d06b5034632980d101fe02bc5638b8726924cbc00640ff820e034404783410ca602bc0ba84950c5e04449a4800d03ce2df464680ff16c904463178abd02e603fc55441078ca613842ad9349108251740ba8ac5094e15240838aa081a3194c0688ac7269217ec0478175092a02bc1a08171068e194c001800d169a07841c382ed05d63ecc388811305a60f049d9847b2c0a0c3c36440d1811e02bc068855b015e0dc42ea83410c5e11b43368b430f76466498040d1a8ba194c9a48341158a17ac329934902ea18bc24a837b106a2a32047c65309c202bc2b095d902764eacb2386790bd2023c4208845158e2b1455483d51529023e9d5813b0ca61584b23808f162a24545c3408f82ea04ec2b0808f169a0ac460a408f849e194c0f082db0baa18bc1a68371011e0e1400c8d34815f0444057856101a20b3c099894b2756263c1588938815f04cc4a580d1059e093c4c883c502d624e405792350f8e4d12068c133132217540d5871101a106ae4c885d50356034620c81112bb205ac32980d123320d440f0817483570444aec8365071a03cc2f2895a82d70444068813300321ed2088c11106ca0cec0688133129626442ea8381120218bc126841282230cec099894b132217540b58111120105ae18e813301e6256c0d5816b24361ed20d5c0f312b617944be833b12d20c74099894b071a24e447482cf05c204b412781aa81a304cc4a5827d059e093c49382df132218ec36785d506020cec32980d104a23372180c133129609f41b382ce84fb249c4c881330d9e4cac3dd91990f861e1421583011202252c0e282072b6a263c328893904fa4c5a215c3412bb20cea209d22f12710d9e493881713210c06099894b049a249c4c885d50966249c1b3893884a304cc4a589910fd21fb413e82cf071217bc1a0833b275613844b48251131d09f6099934902d6) (q (ReplayFast.packedGroup 6 0x1e2c064421ba41a053c1698314841f447c7dd8199204d054e0a98822829305244e741fb947e07e651b81fb041e28f40fc820f147a064c237873d2bb9083e47b8193148617544388a3328561f14298820f05ee5772107c8f7148617544388a3328561eec1078a3916f228d4208855f0cc6093cad48a40841f064c52184a70c7221a4aee8a3b03ee15841a98a3c83f728dc237899903f61f14298923b11ed07ee9a28a4283f3290c51f862f146e07de8f687c30ed21d0c2ea846f28ca0a84308874683e32bcc3d941e581e6254a0c2cfdb1de206146ee41e3890226ca0edc23b279d07562a382c6810b062c12f825b0109073e12a92e8839b05e43a887bb23da1824305935b0a79071e2af80c4837f03cc17141b38056009404241b182e64a8ca5841af81ca07e2038c66d0cde182430585af00e20d520d5c2ad0811067634f86fd051106460bc83c8831f17541f7418d8d760f620c4c5fb0dd105f60cf81991c150406141823b11e502ee08180ba81a7005c19540bb860a5202059c55700c21552036c06d201d02aea7b94fd2b4d02860798958813700842b095d9037e1584055847b0ca65174050815502760e8c1ce802103aa00a4012809b023e15641888c1e8157028409d95d9059e0084055865311ba1584a2e95d900420e940eb8029004e026ca24855505ce37bc52840ab8ac257640df40a187460e7401081d503ae1584aec945d0ca6028404d8029037d028600b81e3064618a428a83170a1d023617581f6804302cc0d683a5011a00840d7839d074605a415e82cf02760abc204819300fa58ec05580a11f320cbc7d840a1951605dc70b8f991f523eec11480a0816706b41d2808d057a00840d781d502d20b3c09d839d0746006a046c39d035e0e940eb808d1e6a517498882231066123c130815529120a4c059408d83aa075c046806f112608ccaec81ad053648340d781d52902006c0aa80b3829e2e7a046c1ad074a06bc04188b280430e8c046813b073a0754010801a8143034c05d836d0dd6137a010c1ad074a008415e839d011a04ec15781af0382194c17e807d01420404055c40902ee2a9c67f8ac081430af47d088991f6610241b88ac107ce2ab2010c08d02760e7405080211cbe50c2010c0a1011a04ec1ce81af01565394191831f0c520082055c1d503ae06bc050839d011a04ec24a8021064202ac63691488157125404185290aea32b2010c2331e6a0e7c1cb80210ae902861ce81af03aa43fc88f80a102aa006e00d828c81430bd417d94891db902360c4839d035a06bc1d281d7011a0a6c79a829308d64522046c1d703aa0e940d781ad073a06240c68e551f8a02341d190ff21a602846e680b302fa063ca7280ab0151063e191831f0c464d2479a417d82aa5224a3e80a48143447c136817d01420a7c76e945d106652220c6c2af232e1fac53d876b04dd06260d681af074a0af408082ce830f2d245a88cff165d05a61558e350546390a0b3c4950441056e99f930882b300341e241558276048a0a9d06d20ca0bfc87a414d9dea0bec889414b837603b41a04149856e1eca035c06b206104de11e81e6823702bc08d8904825f11bc47d40a9a436262c47f862f015225ec24a8653025e1f0c3dd9251233204dc0a4812325ee261a0a4c49503ce07844a482db066e50e209bc36f06ea25240f38122825f4634950812306de0e52054c96719f202ba030c55300c223fc4c580af0c5e4d1c3e1876912ce569c4c3406181560abc05481230c7602bc08d918d0f861eec3e292510e864814298806125ee25aa030c41708de092cb2092870bda14fc230856b011a056403040df8f821d6c3e286470a3a197406f411b99fe23ea054c905015602a4091932f038e046a054c0af0156241405489830a3a191c0f889928153125432981e7024602bc5c2893f26fe1ec43b480a88237052449f40ab815e02ac08d8125886a12244b7411b815625bc0558417120a254449f811b2bb215849d582cf023b0ac44ca411b878a48a438c86f88157046c057811d06de02ac21a84910c5e4df4323851d0f8a20fc17080de815702ac1e2824d06de1784aec82cf0c5e4df41dc87c30cc224c208ec11b015e23ec3178125023a23f2092c62f0bb6512a08ec42f250e110c167411b91f2250c057862f0c264d1a055c24d06de05e48d182e506aa1d9430587c510ad02a6b19896e8127005c68a85e5002e4b9c054825904aa046c04940a98bca4b9c14a829903f602a405581550239048e49680af19fe248208cc0f312c1040685290d3054a395206cc0d9020101360c9804c822f14bc08b4077827601da047c41d286501f6047831c804301f40104117a7d61d12087c37104e504260af867a820324bc49f836f11ed03fe497891b06d624fa06cc0d906e22f7a06cca3306f22c5a06bc1092915035630e88a2819b0d7417892fa814b0be453840a3802e074c1d440919e9a3eec0d1911e811704f41ab8142808717bc2f58aca806700cc9d9803327f6010c1c0813a808700cc021808b228a00cc021808b01223f7a045c1b10115024601980430276024417a808b03623db41d283a30319022e09d93fb2ac217940454091a7f655842f2953101171e7c9f5802385a6008c9334063839e4faa02fc1c527d5010e9d98032806f054c01b403380be00cc16b8262806700cc0d8808a8067) (ReplayFast.packedGroup 6 0x4963af867f27de4722038d1e900e103760928434808345c482880dd05923bd40a880331fbe3494690804107f20fcc1fb916b22c245548bb92d901d20eac2c586d3087642d4120897703263db40e58139002629548454041a0a20cf406e8ef502a200cc7ef8d251a420104024804722c242d40a481cb1be2033c3628013094e106c17a814d0d26422caba912f28fa10a414595931bbd05267ef81992289010611890511dea3f7c020914482871794973821300610496057812519de24fa092c149078a050c057812d02560e1c27080010c5e067428e81250416048c88d83810235050e0a483c5025a04ac1c384e1000202bc28e8f55228205149c18143004a3f045648079038e4d9a0a4c0af029205642ea862f024a19ac3e0875b095e25aa0acc149015e04942f6846f031d05264b780af029211bc4ca945d0abe1cf44c5414987ae17c4057851d0ea504de059911c82634d9c7bd412b815e250c67f8950824b04ac09b81250132048c00c80af025604c409b843510d224ca09bc0ff025602bc098921b0c5e17544c394512b4d04c607f896724360a1a095c0af0c5e175404c812323da1eec902812b02620a1c04c8123015e18bc8f687bb240a04ac2ea813106de46643e0875b0f861e1407f801706ca046c2f2896b095e585421a81ed02ce499c16d82cf0c0e4d7422c4131a40a105c8e4853f0c220d2c159412b8a72005c09883b7080a10d40b38944824b253c1e440ff81e604640f2862f23da1f0c3b480af2b4e257204cc09906d603fc3d985f7128604949d583c5015e590c89b8948824b250c21a80af2576253204cc0ff132a0bd40a783650bee026412982d3062a0714089821919360c1c10093e08133254404c898b015e0b3c09293ab078a25bc9b383890172383c23792911f7d026605785f728ba156c2af811912de260c00083c52bbe179428e82cf0132583a07fc2f502560bd40a786350e02081c0e282cf041a03fa095c33f01fd02ae00b823480bb037cb23400f878a02ac1a0812b0ca644dc33c85550006003402e800f04fe0594240829d13ad04ae05583c5068204ac00687e30cea158c09b81630fae09fa095c0ab0cf2517432980df025501764fe89c302c627c44fa800f00ba078a055c1490ca251740ac8341015618bc8f687c30f821f143b4875b0a6205ac4af85d50c5e27544fa8157078905ae3b48341226e05ac4f984af13f105aead382f7141902ae1a089fd015644dc0b58a0e815727f41e28a1313c602ac1a041498682052432991370cf205641e2816d13c627f450980ab815628720b6c62f23da1eec902816d021e33fc4fa416d99fe27520acc26902b105261a0816d0dc605220b6ca0f13fa05ae95d8a1c8293052467f89f282931474338851d0c5e4b043738a1a82571f8c0a4812b02c6178c13f414b851e0f220a0c19702fa3ddc0cb817d034a386a06fc65301be05ac33a8141073a10320a0c1930776037c32986230c2e4c941ac808b028a04cc03c802526ea030c0a540df848e050411381f902da08bc126823b081a0df4125891b01be24fa11dc2470282194411d893f163e24f211dc24d048e050411381f902da194411d837d0276094211dc22f0ca208ec1bc8b53168e2e84599424d848e05043288871049a09464e88b1f139d09360a08227048e07e40b68643081a0df4125893f123646343e0875b08e1092e0e18003073a4132123c51d045d08ee33a912c844f188c9b140df926e037c8c6416d8ca600020a0c6750282188c9b1823b081a0d941be839d0bb619bc3e0875b0f861e14311836326ea08bc3288653044e03b428e865d02d9050631186430ca208bc11d936310e219d40a080b3228a091c9548361059e318c85a8393065e2e4a124c52d0802443a123c36506fa0e64091911305ba18ec197866d0f8621243c295b5131108ee33a822f0ca2194c11d8995000214741238871131624444b742478c2e0f140968f6b06b230bc7ed423b8282188c9b1822f26ea19443298617047604b40e180010a3a3dac1ac904c8477287c4cf856f135908be3298623045e08ec9b18a64847b089c1b1423b8c4608ec954932f04ba17ec11786510ca62ffc59e8bfd15f618bc19f839b24b61c0211dc22f0ca2194c59e8bfd156e05ac1c586e08267000c099422f845e1944329862326c608ec0fd8a690c5e17544878a2525524cbc1b28a2b288e19aa11dc22f0ca2194c11d823d15721644600423d8c464dd211dc22f04764e343e187690ca608f467f897f154908f611786230bf60974954839b057e081c415423b8ca2194c4c08653126a08bc11d856f059d08ee31786530c464aa49978365254224d409187c1067e57b2117c6530c464d8c535822f15fa18d431886510ca630145a086430bd61764ac0870128860bcc55d422f8ca6188c9b18a6b0ca230145a0932f0ade2aea115c2ed0c9d08a64a0822913a62d7c31791ed0f8a14c45ae8073247508a611495d908122d7c58780730baa4eac17487b284530b541148b5b0abe2d7428e807308f600048b3422996be18bc2ea8b550452512c16a422996be18bcaec840903ee2d72113c25d25dd069e1e295c511920ea42b941a18342069c70c81a31c09069e0d381a51e1d06860d08fc684472fd42aa420f841e03b41dd81930446005c058808b0ca601e41778678844703b40c993b30436)))) (q (q (ReplayFast.packedGroup 6 0x23742dd87b92756194c24a803b00c207d4294850b022e06ea029c3a51352142c07a91ae809700a4a3d8061078e0124a488456809312541ee808e808f5674b1481212a424bb466040318062048c0938152808b0e840a9404183e22fca018c3a1063e041c0908081064250c410194e5074a00c41318337015e524456a4031874a1f6401881b5068252441d289a9001f19dc00740318066044419b8ad5015d00b6052831f024500ae2aa845d00b6095c06e402588de197c2d687a680430ed4a48401381360372003c773261e0e74009815f29ca076414880e5000e45142118e671fbe06941e24013873a1dcc003842117e22c24a2e86530a19001e22e85550586037402d861b0c42074c2ac841f036600bc1d2800701d6004c46485730746028a003c45d0aaa0b0c06e805b0c3618840e9823f0002156420f81b3005e18a43b983a526760c8c00393f30026053c53980910fc5004e12a843c800f016c314861b0c42074c99d832308ba08fc2aa8559083e001c1618001036600bc9878773074a009400985e50041009606e844b039e062c1f1802b029e469c5e1802480570a6c14a8f35004a147c30a816924c90096140809115b2271a010c41f005e1dcc1e7845080274cec1618020800f0b0c310861b047e107c31483a501ca4ecc003933b00260c8c6898021829e0082003c2c3276603943b987830c42186c11f930f2676560c1b986290bca111480b80070186009c0ff8325029e0e0c010c091034d001e314829f0586037407281d9028e4c3c1d2933b06e6562c0138ae9000e31a4477818503fe038411883f9064a4ab41c1813e802702140d4400b80b6064c2aa84a508ba05141dd4009882a0372003c021000e30ac003868700420aec0228009027a01fc03c80c528ba0192004c007004200ac01280c500f6517410f400780421a1c0298049032606b40238089000e002417a80170016520401685010a12060c0698012805b011c343804900a6064c0448021035a001c00482f50016005c8af80bb061a004e18480da8017002c05b8fcd019e3b8a005cfdb019e3bc2004c00700da0084343804701120a7c0c9805300aa015c09d81cb211e099ca3e8009001602dc68c8d1d1fb6422477880cf05fe004c89683992221002e02980491a023f3467e91351dc641fc0be8013188a0e6488340098276001c01086870112012408180091f9a44d48af817d261608541a380d680131a1c8ce84a702ba0084023829f03260154044806d00ae04ec847826728fa014c0e586c50e3a001c05f800b00b202dc065908922a209ac1df830b1bb9001e3438047000e5764a40400780421a1c0d68047018201240038ee30082005c004839f03be165c0ee83e1006200b41d9824301b5002617a806d008e0a7c029805500b23ab4004826727f6247a020c0071dba3a1c036804701120a7c0c9805500ae04ec847817d04ce0d1c1a483831da9001e036804701120a7c0c9805300aa015c02480071f9a44d4067817f02fa0bd48478347188a099c1c1400780421a1c0d68047056a022406082bb0326014c02092d9236200b400382f5019e3f8a003c0530326001c02a813b04ea072c08a81970d8a12b43529105104e41f2016c687046e0584b1c802d02160fac2cb804b068901060108687008e022405f80c10326001c029805509c2140409c85090196010444983fd07ba012c09d8115010e03ba020c687011200840d68047017e145c03682bb008201bc06dc2b5074d0106020911280df1a1c09c80cb09c2064c003805300aa015c07b806f07fa0f7c1cf80db0276118c0438c9881ef0a7c0418217046649ec10e85d1211e045423184ad191209ac83e40cba3c2085c770406d80421a1c0d68047056a022405f82b90326001c029805500b2012486e8fa9016e439c03680f70a0214241d3816b1d7a37c406584a721d2436c1fd957482d7034ca4440f7816e439ca4092d91d7a436c065c4ad1be101b6873823702c2224c77083fd21b601b40e886c50d8e1a943ab81f309c252040338ebd095a2172044c687035a0224024903f004205ac8d8905481131a1c0d68049207e008402380bf011208e482a4089911e4152023c02128ba1e92010c687011200840238fff01121a1c07b80cb1852032207bc04701124fac6d080492156014c02a81931f3206040e586c50d260f44214945d0d66478485788392151021e0298059010d0226023868700a602240c981ad1f323ffc07b816d05ea06720b6c04701ee1a1c04490a5035a3ffc7cc813b02da05f20cec0cf29023aca07bd5d901131a1c04480471ffe42949d98da11f32060407b4197800e014c64b8e8708c63e1a0bec05300aa066419691d68043008407292fb004a030a0b6c34701b905ae09c81b882a30c44830414d987205d203bc14d13a201dc3c28151135a489c50f4077868201dc237815882cb037c33c8163855e003203bc16502c6278c06f83c504d2465c4de8151135a17bc4f0899f00ee176450e86050f3a09c20b2c771251a28220b1c163068e1c540a889ad078a00dc3bf89d082c705444d6824f0cce1dc42b3851726f62fa45078a090ab633cc2a483d313de056423d8d0b0b7105660ac89fd23da1f0c3c289c302a205344d3922713f5056631789fc82a317ec007414d8bee003a00dc15f0035028e051854b03aa1d320a4c13b01b9) (ReplayFast.packedGroup 6 0xe747dd802d0026007c88f8091034a522472593b311910126006802c808b0114016851f0026007c367802d00a2014c90d80490bae0d94ad687710e761d0c216926f013a086c30a4053802600b4006800680a3004c016805100261dcc987802d001a51742d38fe280a3007c0b88173006e0ddc56f4045805a0034022404984520dc41b48aec808b004c00f803f0026007c0228047a9120eea022c5d1005900fe9d980ec807308b46c6402d805a011401680dd152e0462016c03f024604ac009801f005a4d9c04c80af0ee600e44b78c3508de3ed2016c03f024604ac009801f06d64cac3dd9205233202bc3b982e5007230d40168967016611bc892403f81ba00fc091812b0026007c023855b0ca64d2416780990f321c4ca0d893e808f00fc022c1230256004c00f8817059e57bc06e403f824604ac06e8013003e00fc0228817184e0b3a022c013003e04ac9b3812b01ba194c9a482cf07123f1201fc013024600e404c80af0256037400f803509ea00fc0168137016640940cc8fb8807f04ac00f9367026225bc4c58fb31212067c2f6841708c24a3ca494039815e04ac0918013003e0d941c1802d26ce25bc4c580390e7e462c67592a68073105c23785ed2632015408282ce805b03cc99588170f861eec1678743240a466408985fb05ca02d44b389590bda07242078054805317b423787930c01004e09d80dd002605541c1812b06ca158402293ab049e58ec01085d5265619343e189310cc224da010c11d127d004e010813b00260022010c13b0ac2037200fc34102b233fc03b401d835610240f78228801f0074aca801f001e058c167401d803e007400782cf055e059400685f700520d94010802d158e2aa401e8a7f156e1504562402d805a01dc54081c3067e41541d19116805b18bc8f687c10eb633fc9bf8a7c80432a345488cff150d007e9069209265e003400e83c507620e7400f963b00422794200921b08f60c4409a401fa4124cbc006837f01664dd430e80df073617ec01f947d024600741e2839907620e742b1801f02b61f6200fc1fd0fb232e461d808b03321df47f0401d81be21c401685fb265e576409d8155000200740c4803f018248348cb937506ca0e64059947d0c3a0cd400f8d1503fa100404f8248803b0e6c1d0801c805b003c1578318803f04ec46e80a10232079424380f3003e0b52007c00f07360e8400e82af074a0a7c8cb835d06be00a466082f10b8e003409e83c506be210c2e081e8803b007409d8039008e2152007c065001e465c1ce83a300ae0b2c06f930f009219dc157816506ba01441e2861d03f609dc1c5802c80930184007402f824a1a02007c0df001e012433c85c700a60d8ca2e861d05e21bdc430823501164cfc5ed808116fe05d41f289a9005e155202cc5d503610126032829f00ae003c1658049074e5944112404987620dfc1be80030266048c1e2805911fe58ec5cb804880b32414b2188fa801f016402b82cb001e014c1a0807702b218bc161919703ee266a029c05700ba014a007c00f00cb015c157805380fa04ec0aa919700a50166421819300ae0b2c14f83bb0cee4a440b29197026a04bc057405780ae016407c8193053e0e7435080e50b4901861ce802880b3015c0c9805b053e01640a0405b873a033202cc23d0192187403c808a80af015c02c83410baa18bc8f583db02b1016615785ef02aa18ec8fc405780ee0abc2f7813b02aa24fca65899280ab11bc23040538596241447d86350be501468cb80f08097126c1154049832605ba011c38100450116aec802b07020c6201dc41706e205dc03893d28073037c134402b8136158400440218dee4dd2004d45d004206e40dd80092bb2237432981392c764fac2dd802b092a00e468981f50a521a3c03e81170aae014a01cc02b0042002446e85bb037657649f5963b00720e9c073801d05b2318424184150276098c04680690aad00e601081bb00125764015945d2c7623742dd85c527d6194c01d801703c20c2420a851b0166224401c403b82761e2c0ca80b3090600e62298054805700840dc94e5005500c602081b716720ac45b8402b8042002446e85c50b7606ecaec93eb082a00ac3ed8054801300840dd8029006200249f58def0c46038c0dc945d02920c8c19381610742311c8dc805f25d100c63c480208053037c9594021841e01dc010820f02b201dc3098340804318bc8f68076803b0e9401d8871283a0ef4ace8029009200742ab8555016606f41818499078e4d8c12280210c3a17dca1083e900725204111401d807656741de941d003a06f401880f527c600843148594806300eca0e959d003a06f41de802901be012c1d783c703ce011c091803100a20d840ed8044806301e4a8b83a10061012eb1e8210803b00ecace83bd10e2028490681e508f60c4468291390232175416785f5003a06fc21382a923dd007616791390052037ca0e82690246012c08f80790e36031c00e404ba24a3ba460f82ff292e4202024c03b2b3a0ef4a0e887100fa0e942b088dd10d6127c3dc83a10b8a048c08f8021009226a493581f50a6e4c8402581508093155c2aa80b3009207d201dc07d059200ec08c81e50baa18bc1ed91ea80ab0c445c4403b81ba15841d095d90f72237401d805500620404a9982e680ab03742b0802b007703741d285612bb2)) (q (ReplayFast.packedGroup 6 0x4e042d481a08013003c06c802100060704004800b28ba026c014800108de004400a820906da0f9c5318a6b14de486c28e873714a500563d98b7b001a0f5c28e838f22bd00460078cff0041002600780210012007c008837106f24d143e2853110be48ea008c00f0006004c00b800906b20e8c3b9801f074a03640088a4d002a58ec0028b7b186a07ac794812d2766356a00ac003001e004c00b8359003e00c401b8b81001e004c00c80288023000c0078013002e00241ac801f01b205c41c3820906da3c0c5318b270ab600ec00c8a6e8013003c0108003038215842af802908de0024006836d07ce29ba006cb7b0e7a2e02004c00f004211bc00181c10baa0dc41bc802f1491000e011801f0012003400b80030022003c33b8675002a10549d980ad108608941d34015803e005c99f8015006a210c0c193b305d60c245a783a701f6034466d813502f6001406c85e50aad008e004800f004615842af803300764d1431787c10f761d6c9028043021e2f2c2578bbe80872d8c2578b6680772dac0218bcc806700cc01d8c0d25762fe201dc46f0e7a1dba019d3450c5e59043e1851d0ed2569c5bb803b17ed002600780110026008400581b9009a11bc00481bb0066011431b80e90a4e03f2022d481061a013a01ec5fb039100ce9fd956100be10dc0314023801e0082008c011003e002c00182630f3e4ecc04b40118022098c001803303750046008813b007a00240248561290206d49fd95610bca008a008c79f002200f600181bb008a4fea018c55500660f2a010c07d0016000c01e806700fa00c40ba80130ac602c423d8433092e008400b867503d604d40c180e5018a1dcc1b983cd01a900c60ba921b00fa002c001803d00ce00c45a68b8717fe012c6054031807a01f43da80670c5e00c45be8b7525922c62018c03d00ce0dc47d98387167a01645a14029800e220c1bc836d16d5009e5998371162100160108a970062001424b8174800b00a40028003000d00162378031094a125c01485430abe1194010841f003e0004053800513ca001c99f879e800b007c08483a50dda562c9c093b30fb6009c03a886308ae113c0418407000900c60078013000e00a42af801f0002008400180b1243605d423780a713ca4c3c90d800f0026005c2af801f0cea0e8c0c181d30dda0bac18f938103de07fa014c021000e15240ba846f009a002a010c02108e60144010847308de2e649a287bb2332003c0398007106a007c2af804c8043003c039960500fa007c0038ce906e2323c980400781fe003c06e812b0042011c00b80070cee156c014816705b60bac176833700620f041a7811a8063011c00780dd002e04ac003855b0052059c17580ff05da06f42b0801f0cee008416781cd015224dc2f2818b121e096432a8988800f003c06e8653025600842ea8047002e4d241678031005218bc0b382db066e33741b2802b000d00c600780dd152e03fa010c031059e003c06e812b00a64eac2b0802080a7003c06e896f0256011c00f80532c76262a029c53902f200640144031801e037409580472bb257bc4b78031003e262c9b3801880a3245c59040198326002c00c803d0ac500660c9800b082e11bc2b18bef0ca6078419b8fbf00322dfc448928b0156210a00cc65303263efc5bf928b00322d2c5228842808700a4028865317a6010c00f817900a6011c00b81e105d625bc59981c3070e3df41ac83a316963c0c7d58fc7066650247c9405380a2014c02a84f1005214a4967405580a200a4021801f02f2167c7e383871665014e01480510016010e24a86530ac24eacaec8bd900862ab4029952b0a1e0f4c28b89b117ad014e0948b3305c24642028c00f24ea2f1c5998bd30a3a2f1c24882e10c8e24945eb404b82f2124432382e10df604b41c394b50dfa1d3c13d4029805200c40ba804b001e16cc2448041977a08245994029806200a402083c90c0621a40ba40418052174c1e44029806200a40ba804104120edc5944041876e2eca014c5d502ea049401440318062012c0ba804100a205d4240841708de2fbc4bc405182ea01045de848b17d24a6c4b7404182f2175431792870f7e055c4b140318096007c9d595d902ea00c467f93450f861e1455182090db22cc2018c1752bb24eac2b0800f008206dc01882b109022cca025c00f02960f241048b2b079218cc5f4964102e901262b093eb04f100b65fc837116e5002e016801f01da001c016804a800f003c0098017000e0144024802d267e002c00f80af0256037402993091352238c02a86b30a16100c7ef841b032101569d987cd078619e2029c0dd015e004c00b85570aaa125426d81e108720cdc03540518c42188c0078013002e014411080dc80a300b400f80ed00974ecc003933f0ba101260078013002e08d4003402d800e016c003815f0026006600b808a800f006401683a5261e001c00780130096002c00f83a3031a03941b9958306460c7c90380d50aae0f1c0a1820480330e7401640078016007c00385550335002e00c874d000e007c005854c8033012401680190092007c05e80ec80330b0c00c801280930b0c0098019084a562c9c1818d003d011e0078012808b0e041bf8012807f17ac0c7402d877606e400f40138026007c022802d009200fa016c045005a004c00f8049008e1742022c049008a) (q (ReplayFast.packedGroup 4 0x400d80050a3a43cc7a4911b218e1b447db4005800600241d1800f0026006c1d282f50042002c006846f000a2f1c5b18521177d003616291188017006c2328c3507fa102c9f1859900161a9c56c400b968200fc59f40098012003c010800300160044006945d002a0064001800f0042517400a846f0056000400e814d0a3a2dec015945d180a000c0eb83a5001e00840e083e717f20254158829315760e7c0e2401da2ce45d42058c348033003c0108b53005600945a0401588de1dcc9878c350b4e45ba006c009001600440078021000607040068b1707ce2d1c2ad8b412576061a006c00f00420024005801108de000c0e080150abe00ac00683e70b6e00b200ac00f004211bc00980170006007c3b98359186a005401b80311f7e00641c38b80802b000c3b98c35001e004c00b8359003e0084237855b002a00745bd829f017204b49c08dfc802b0e1c0b88fbe8023003c0018b6b004e00ec00280110ab6157c9c18bc7003e1dcc0968387186a3d4a008c00f00762dac0208497000a000ca2e854917b22e642eb82e9155a044c02681ae80170024007800306e2004458883a5002a002ca2e802b0f6604345b14015801e00849a287c50a62004c00b8003038215ac4aa856900e62d8428b851d01262d8c01c8561007a007c3b9930f06b2) (ReplayFast.packedGroup 1 0x1c001839d001e004c00b80030012000404d801f0ee64c3c1ac85a922423ef40d18f4e8003000c00483a50746003c00982f50042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33151 : (runProg 6 (evenMask 217) (s33151,get4 s33151 0) p33151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6643 := (m.poolC false [34, 46] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126) 128)
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4059,(R Z7421 u52 52),(R u1 Z4 1)⟩,⟨(R Z914 u114 114),Z5013,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1854 68),(R Z5802 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z6913 u46 46),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z4388,(R Z7553 u46 46),(R u68 Z172 68)⟩,⟨Z1113,(R Z5206 u126 126),Z1113,Z1113⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6266 u77 77),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3337,(R Z7062 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4761 u78 78) u112 112),(R (R Z7703 u52 52) u95 95),(R u1 Z398 1)⟩,⟨Z1310,(R Z5395 u126 126),Z1310,Z1310⟩,⟨Z2230,(R Z6643 u47 47),Z2230,Z2230⟩,⟨Z3577,(R Z7178 u77 77),Z3577,Z3577⟩⟩,⟨⟨Z654,(R Z4871 u78 78),Z654,Z654⟩,⟨(R u96 Z1537 96),(R Z5564 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2585,Z6783,Z2585,Z2585⟩,⟨Z3786,(R Z7301 u77 77),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4104,Z7447,(R u65 Z24 65)⟩,⟨(R Z968 u91 91),Z5057,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),Z5970,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),Z6940,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z249,(R (R Z4548 u103 103) u126 126),(R Z7599 u95 95),Z249⟩,⟨Z1132,(R Z5251 u112 112),Z1132,Z1132⟩,⟨(R u121 Z2125 121),(R Z6334 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4788 u78 78) u103 103),(R (R Z7739 u52 52) u95 95),(R Z488 u78 78)⟩,⟨Z1336,(R (R Z5447 u91 91) u112 112),Z1336,Z1336⟩,⟨(R u60 Z2252 60),(R (R Z6689 u46 46) u47 47),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3610,(R Z7198 u46 46),Z3610,Z3610⟩⟩,⟨⟨Z716,Z4921,Z716,Z716⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5667,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6815 u47 47),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3835,(R (R Z7334 u77 77) u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4225 u112 112),(R Z7472 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5097 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,Z6050,Z1965,Z1965⟩,⟨(R u121 Z2982 121),(R Z6978 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z321,(R Z4614 u126 126),Z7644,Z321⟩,⟨Z1178,(R Z5290 u126 126),Z1178,Z1178⟩,⟨Z2173,Z6454,Z2173,Z2173⟩,⟨Z3462,(R Z7119 u95 95),Z3462,Z3462⟩⟩,⟨⟨(R Z543 u91 91),(R Z4814 u78 78),(R (R Z7788 u47 47) u95 95),(R Z543 u91 91)⟩,⟨(R u60 Z1404 60),(R (R Z5479 u91 91) u126 126),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R Z2320 u46 46),Z6737,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3683,(R Z7244 u46 46),Z3683,Z3683⟩⟩,⟨⟨Z758,(R Z4954 u91 91),Z758,Z758⟩,⟨Z1735,(R (R Z5718 u103 103) u112 112),Z1735,Z1735⟩,⟨(R u117 Z2741 117),(R Z6844 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3876,(R (R Z7365 u77 77) u95 95),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4314 u91 91),(R Z7513 u95 95),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z5151 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u47 47),Z6146,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7025 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4737 u78 78),(R Z7675 u47 47),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R Z5333 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z6519 u46 46),Z2189,Z2189⟩,⟨Z3536,(R Z7150 u52 52),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4847 u78 78) u126 126),(R (R Z7827 u46 46) u47 47),(R u68 Z580 68)⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z5532 u103 103),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u127 Z2446 127),(R Z6762 u52 52),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3737,Z7278,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z843 65),Z4974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5759 u126 126),Z1805,Z1805⟩,⟨(R u53 Z2762 53),(R (R Z6879 u46 46) u52 52),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z4010 u78 78),(R (R (R Z7393 u46 46) u52 52) u77 77),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4066,Z7428,(R u1 Z10 1)⟩,⟨Z926,(R Z5019 u126 126),Z926,Z926⟩,⟨(R u68 Z1862 68),(R Z5818 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z6919 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4398 u114 114),(R Z7558 u47 47),(R u1 Z176 1)⟩,⟨Z1118,(R Z5213 u91 91),Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R (R Z6278 u46 46) u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R (R Z7066 u52 52) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R Z4770 u78 78),(R Z7719 u46 46),(R u65 Z427 65)⟩,⟨Z1317,(R Z5403 u114 114),Z1317,Z1317⟩,⟨Z2235,(R Z6659 u46 46),Z2235,Z2235⟩,⟨Z3583,(R Z7183 u77 77),Z3583,Z3583⟩⟩,⟨⟨Z660,(R Z4878 u78 78),Z660,Z660⟩,⟨Z1567,(R Z5572 u114 114),Z1567,Z1567⟩,⟨Z2639,(R Z6789 u46 46),Z2639,Z2639⟩,⟨Z3801,(R (R Z7305 u52 52) u77 77),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4126,(R Z7451 u52 52),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z5077 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R Z6944 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z264,(R Z4562 u112 112),(R Z7609 u47 47),Z264⟩,⟨Z1143,(R (R Z5261 u103 103) u112 112),Z1143,Z1143⟩,⟨Z2138,Z6362,Z2138,Z2138⟩,⟨Z3417,Z7089,Z3417,Z3417⟩⟩,⟨⟨Z493,(R (R Z4793 u78 78) u114 114),(R Z7757 u52 52),Z493⟩,⟨Z1340,(R (R Z5455 u91 91) u103 103),Z1340,Z1340⟩,⟨Z2270,(R (R Z6702 u47 47) u52 52),Z2270,Z2270⟩,⟨Z3632,(R Z7213 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R Z729 u47 47),Z4927,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u1 Z1663 1),(R Z5678 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6824,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3858,(R (R Z7340 u47 47) u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4234,(R Z7477 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5107,Z1023,Z1023⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6997 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4623 u112 112),(R Z7648 u46 46),(R Z332 u103 103)⟩,⟨Z1182,(R (R Z5301 u114 114) u126 126),Z1182,Z1182⟩,⟨Z2177,Z6470,Z2177,Z2177⟩,⟨Z3472,(R Z7125 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z548 4),(R Z4818 u78 78),(R (R (R Z7794 u47 47) u52 52) u95 95),(R u4 Z548 4)⟩,⟨Z1450,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1450,Z1450⟩,⟨(R Z2342 u125 125),Z6741,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3710,Z7252,Z3710,Z3710⟩⟩,⟨⟨Z771,(R Z4958 u91 91),Z771,Z771⟩,⟨Z1749,(R (R Z5725 u103 103) u112 112),Z1749,Z1749⟩,⟨(R u117 Z2747 117),(R Z6851 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3881,(R (R Z7373 u46 46) u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4330 u91 91),(R Z7522 u95 95),(R u68 Z160 68)⟩,⟨Z1087,Z5160,Z1087,Z1087⟩,⟨(R u56 Z2033 56),(R Z6170 u77 77),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7038,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4743 u78 78),(R (R Z7682 u46 46) u47 47),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5356 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),Z6549,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3543,(R Z7159 u46 46),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4852 u78 78) u103 103) u112 112),(R Z7835 u52 52),(R u68 Z587 68)⟩,⟨Z1506,(R Z5537 u103 103),Z1506,Z1506⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6768 u77 77),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3756,(R Z7283 u46 46),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),Z4993,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u103 103),(R (R Z5768 u112 112) u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2806,Z6888,Z2806,Z2806⟩,⟨(R (R Z4021 u78 78) u112 112),Z7401,(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4080 u103 103),(R Z7432 u52 52),(R u1 Z14 1)⟩,⟨Z940,(R Z5029 u112 112),Z940,Z940⟩,⟨(R u53 Z1874 53),(R (R Z5838 u112 112) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R Z6926 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4514 u103 103),(R Z7574 u46 46),(R u65 Z202 65)⟩,⟨Z1122,(R (R Z5220 u91 91) u126 126),Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩,⟨⟨Z459,(R Z4776 u78 78),(R Z7724 u47 47),Z459⟩,⟨Z1325,(R (R Z5420 u91 91) u103 103),Z1325,Z1325⟩,⟨Z2239,(R Z6666 u52 52),Z2239,Z2239⟩,⟨Z3591,Z7189,Z3591,Z3591⟩⟩,⟨⟨Z669,(R (R (R Z4887 u78 78) u112 112) u126 126),Z669,Z669⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5654 u103 103),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2648,Z6798,Z2648,Z2648⟩,⟨Z3826,(R (R Z7317 u47 47) u77 77),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u112 112),(R (R Z7458 u47 47) u95 95),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z5086 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6964,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4568 u114 114),(R Z7621 u52 52),(R Z279 u78 78)⟩,⟨Z1155,(R Z5270 u112 112),Z1155,Z1155⟩,⟨(R Z2159 u46 46),Z6379,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3424,(R Z7098 u95 95),Z3424,Z3424⟩⟩,⟨⟨Z515,(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R Z7764 u46 46) u52 52),Z515⟩,⟨Z1347,(R (R Z5459 u91 91) u103 103),Z1347,Z1347⟩,⟨(R (R Z2291 u112 112) u124 124),Z6719,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3641,(R Z7224 u47 47),Z3641,Z3641⟩⟩,⟨⟨Z740,Z4938,Z740,Z740⟩,⟨(R u65 Z1698 65),(R (R Z5696 u114 114) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z6830 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3862,(R (R Z7350 u47 47) u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4270 u103 103),(R (R Z7483 u46 46) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5131 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,(R Z6106 u77 77),Z1973,Z1973⟩,⟨(R u127 (R u121 Z3036 121) 127),(R Z7004 u95 95),(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4666 u112 112) u126 126),(R (R Z7656 u46 46) u95 95),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R (R Z5316 u91 91) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2181,(R Z6482 u47 47),Z2181,Z2181⟩,⟨Z3493,Z7132,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4824 u78 78) u126 126),(R Z7809 u47 47),(R u4 Z557 4)⟩,⟨Z1470,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1470,Z1470⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z6745 u47 47),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3719,(R Z7258 u95 95),Z3719,Z3719⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4964 u91 91) u126 126),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1763 u114 114),(R (R Z5733 u103 103) u112 112),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2753,(R Z6861 u52 52),Z2753,Z2753⟩,⟨(R Z3982 u78 78),(R Z7383 u77 77),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4361 u91 91) u126 126),(R Z7529 u52 52),(R u68 Z164 68)⟩,⟨Z1098,(R (R Z5172 u112 112) u114 114),Z1098,Z1098⟩,⟨(R u56 Z2040 56),Z6210,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3183 u46 46),(R Z7051 u52 52),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4749 u78 78) u126 126),Z7691,(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5366 u103 103) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6581 u95 95),Z2220,Z2220⟩,⟨Z3548,(R Z7164 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z602,(R Z4859 u78 78),(R (R Z7843 u46 46) u47 47),Z602⟩,⟨Z1510,(R Z5549 u126 126),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6773 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3761,(R (R Z7290 u47 47) u52 52),Z3761,Z3761⟩⟩,⟨⟨Z882,(R Z5002 u103 103),Z882,Z882⟩,⟨(R u4 Z1825 4),(R (R Z5777 u114 114) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R Z6899 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4026 u78 78) u114 114),(R Z7407 u46 46),(R (R Z4026 u78 78) u114 114),(R (R Z4026 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4095 u112 112),Z7439,(R u65 Z20 65)⟩,⟨Z956,(R (R Z5040 u112 112) u126 126),Z956,Z956⟩,⟨(R u53 Z1887 53),Z5954,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2932 121),(R (R Z6930 u52 52) u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4530 u103 103) u114 114),Z7582,(R u65 Z214 65)⟩,⟨Z1126,(R Z5233 u126 126),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z6322,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7077,Z3378,Z3378⟩⟩,⟨⟨Z466,(R (R Z4782 u78 78) u126 126),(R Z7735 u95 95),Z466⟩,⟨Z1330,(R (R Z5443 u91 91) u103 103),Z1330,Z1330⟩,⟨Z2243,(R Z6677 u47 47),Z2243,Z2243⟩,⟨Z3596,(R Z7193 u95 95),Z3596,Z3596⟩⟩,⟨⟨Z708,(R Z4906 u91 91),Z708,Z708⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5661 u103 103) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2660,(R Z6804 u52 52),Z2660,Z2660⟩,⟨Z3830,(R (R Z7329 u47 47) u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4194 u91 91),(R Z7464 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5092 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,(R Z6022 u52 52),Z1961,Z1961⟩,⟨(R u57 Z2952 57),Z6972,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z301,(R Z4593 u112 112),Z7637,Z301⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2166,Z6422,Z2166,Z2166⟩,⟨Z3430,Z7112,Z3430,Z3430⟩⟩,⟨⟨Z526,(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R Z7783 u46 46) u95 95),Z526⟩,⟨Z1364,(R (R Z5471 u91 91) u126 126),Z1364,Z1364⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨Z3651,Z7232,Z3651,Z3651⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z4946 u114 114),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨Z1720,(R (R Z5711 u103 103) u114 114),Z1720,Z1720⟩,⟨(R u53 Z2736 53),(R Z6836 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3868,(R (R Z7358 u46 46) u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4286 u112 112),Z7506,(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R (R Z5141 u103 103) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1978,Z6126,Z1978,Z1978⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7018 u46 46),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4702 u126 126),(R Z7663 u46 46),(R u4 Z346 4)⟩,⟨(R Z1231 u120 120),(R (R Z5321 u91 91) u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2185,Z6510,Z2185,Z2185⟩,⟨Z3503,(R Z7139 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z564 4),(R Z4841 u78 78),(R Z7820 u47 47),(R u4 Z564 4)⟩,⟨Z1478,Z5523,Z1478,Z1478⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z6755 u95 95),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3729,(R (R Z7262 u47 47) u95 95),Z3729,Z3729⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4970,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1787,(R (R Z5745 u103 103) u126 126),Z1787,Z1787⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6872 u52 52),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨(R Z3996 u78 78),(R (R Z7388 u46 46) u77 77),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4374,(R (R Z7537 u52 52) u95 95),(R u68 Z168 68)⟩,⟨Z1105,(R Z5193 u91 91),Z1105,Z1105⟩,⟨(R u56 Z2050 56),(R Z6234 u77 77),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7057 u77 77),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4754 u78 78),(R Z7695 u52 52),(R u1 Z389 1)⟩,⟨Z1299,(R Z5375 u112 112),Z1299,Z1299⟩,⟨Z2224,(R Z6622 u52 52),Z2224,Z2224⟩,⟨Z3568,(R (R Z7170 u47 47) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z615,(R (R Z4866 u78 78) u126 126),Z615,Z615⟩,⟨Z1520,Z5554,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6777 u52 52) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3776,(R Z7296 u77 77),Z3776,Z3776⟩⟩,⟨⟨Z895,(R (R Z5006 u103 103) u114 114),Z895,Z895⟩,⟨(R u4 Z1836 4),(R Z5794 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2845 117),Z6905,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R Z4044 u78 78) u126 126),Z7416,(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4061 u91 91),Z7423,(R u1 Z6 1)⟩,⟨(R Z915 u114 114),(R Z5014 u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1857 68),(R (R Z5805 u114 114) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z6914 u47 47),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z4390,(R Z7554 u47 47),(R u68 Z173 68)⟩,⟨Z1114,(R Z5208 u91 91),Z1114,Z1114⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6270 u77 77),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3339,(R Z7063 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R Z4763 u78 78),(R Z7708 u46 46),(R u65 Z415 65)⟩,⟨Z1311,(R (R Z5397 u112 112) u114 114),Z1311,Z1311⟩,⟨Z2232,(R Z6646 u52 52),Z2232,Z2232⟩,⟨Z3579,(R (R Z7179 u77 77) u95 95),Z3579,Z3579⟩⟩,⟨⟨Z655,(R (R Z4874 u78 78) u126 126),Z655,Z655⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5566 u112 112) u114 114),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2613,(R Z6784 u95 95),Z2613,Z2613⟩,⟨Z3787,(R Z7302 u77 77),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u126 126),Z7448,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z5058 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1914 117),Z5974,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2938 121),Z6941,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z250,Z4554,(R (R Z7601 u46 46) u95 95),Z250⟩,⟨Z1134,(R Z5258 u103 103),Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R Z6338 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,Z7085,Z3412,Z3412⟩⟩,⟨⟨Z490,(R Z4790 u78 78),(R Z7751 u47 47),Z490⟩,⟨Z1337,(R Z5449 u91 91),Z1337,Z1337⟩,⟨(R u60 Z2254 60),(R (R Z6690 u46 46) u47 47),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3611,(R Z7199 u47 47),Z3611,Z3611⟩⟩,⟨⟨Z717,(R Z4922 u91 91),Z717,Z717⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5670 u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6818,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3837,(R Z7337 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4226 u112 112),Z7474,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5100 u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z6054,Z1966,Z1966⟩,⟨Z2999,(R Z6979 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z328,(R Z4616 u126 126),Z7645,Z328⟩,⟨(R Z1179 u95 95),(R (R Z5292 u112 112) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2174,Z6462,Z2174,Z2174⟩,⟨Z3469,Z7122,Z3469,Z3469⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4815 u78 78) u103 103),(R (R Z7789 u52 52) u95 95),(R Z544 u91 91)⟩,⟨(R Z1415 u32 32),(R (R Z5481 u91 91) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2322,Z6738,Z2322,Z2322⟩,⟨Z3684,(R Z7246 u52 52),Z3684,Z3684⟩⟩,⟨⟨Z762,(R (R Z4955 u91 91) u103 103),Z762,Z762⟩,⟨Z1736,(R (R Z5719 u103 103) u114 114),Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R Z6845 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3877,(R (R (R Z7366 u46 46) u77 77) u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4322 u91 91),Z7516,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z5155 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2002 u47 47),(R Z6153 u46 46),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7027 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4739 u78 78),(R Z7676 u52 52),(R u68 Z361 68)⟩,⟨(R u57 Z1250 57),(R Z5338 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2191,(R Z6526 u52 52),Z2191,Z2191⟩,⟨Z3539,(R Z7155 u47 47),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4849 u78 78) u103 103),(R (R Z7828 u46 46) u52 52),(R u68 Z581 68)⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z5533 u103 103),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6764 u77 77),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3738,(R Z7279 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R Z4977 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),(R Z5761 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2763 53),(R (R Z6881 u47 47) u52 52),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4014 u78 78),(R (R (R Z7395 u47 47) u52 52) u77 77),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4068,Z7429,(R u1 Z11 1)⟩,⟨Z932,(R Z5022 u112 112),Z932,Z932⟩,⟨(R u68 Z1863 68),(R (R Z5821 u112 112) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),(R Z6920 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4402,(R (R Z7561 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1119,(R Z5214 u91 91),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R (R Z6286 u52 52) u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7068,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R Z4772 u78 78),(R Z7720 u47 47),(R u65 Z428 65)⟩,⟨Z1319,(R (R Z5406 u114 114) u126 126),Z1319,Z1319⟩,⟨Z2236,(R Z6661 u47 47),Z2236,Z2236⟩,⟨Z3585,(R (R Z7184 u46 46) u77 77),Z3585,Z3585⟩⟩,⟨⟨Z663,(R (R Z4881 u78 78) u126 126),Z663,Z663⟩,⟨Z1570,(R (R Z5575 u114 114) u126 126),Z1570,Z1570⟩,⟨Z2645,(R Z6790 u47 47),Z2645,Z2645⟩,⟨Z3803,(R Z7309 u77 77),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u91 91),(R Z7455 u95 95),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z5079,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5990,Z1937,Z1937⟩,⟨(R (R u121 Z2945 121) u125 125),Z6953,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z270,(R Z4563 u112 112),(R Z7615 u47 47),Z270⟩,⟨Z1146,(R Z5263 u103 103),Z1146,Z1146⟩,⟨Z2140,Z6370,Z2140,Z2140⟩,⟨Z3418,(R Z7091 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z509,(R Z4794 u78 78),(R Z7759 u46 46),Z509⟩,⟨Z1343,(R (R Z5456 u91 91) u103 103),Z1343,Z1343⟩,⟨Z2272,(R Z6715 u77 77),Z2272,Z2272⟩,⟨Z3633,Z7217,Z3633,Z3633⟩⟩,⟨⟨(R Z731 u47 47),(R Z4930 u112 112),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u65 Z1689 65),(R (R Z5687 u112 112) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z6825 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3859,(R (R Z7344 u77 77) u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4246 u126 126),(R Z7479 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5108 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨(R u57 Z3013 57),(R Z6998 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4642 u126 126),(R Z7649 u47 47),(R Z333 u103 103)⟩,⟨(R u56 Z1186 56),(R Z5305 u126 126),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2178,Z6471,Z2178,Z2178⟩,⟨Z3488,(R Z7126 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4819 u78 78) u112 112),(R Z7801 u52 52),(R u4 Z551 4)⟩,⟨Z1455,(R (R Z5489 u91 91) u112 112),Z1455,Z1455⟩,⟨(R (R Z2344 u77 77) u125 125),Z6742,(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3713,(R Z7253 u46 46),Z3713,Z3713⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4959 u91 91) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1760,(R (R Z5726 u103 103) u114 114),Z1760,Z1760⟩,⟨(R u117 Z2748 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3975 u78 78),(R (R Z7379 u46 46) u77 77),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4338 u91 91),Z7525,(R u68 Z161 68)⟩,⟨Z1088,(R Z5163 u126 126),Z1088,Z1088⟩,⟨Z2035,Z6174,Z2035,Z2035⟩,⟨(R Z3180 u64 64),Z7042,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4744 u78 78) u112 112),(R (R Z7683 u46 46) u52 52),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R Z6554 u46 46),Z2213,Z2213⟩,⟨Z3545,(R Z7160 u47 47),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4853 u78 78) u103 103) u114 114),(R (R Z7837 u46 46) u47 47),(R u68 Z589 68)⟩,⟨Z1507,(R (R Z5540 u103 103) u126 126),Z1507,Z1507⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6769 u77 77),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3758,(R Z7284 u47 47),Z3758,Z3758⟩⟩,⟨⟨Z859,(R Z4995 u112 112),Z859,Z859⟩,⟨(R Z1817 u103 103),(R Z5769 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6891,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,⟨(R (R Z4022 u78 78) u112 112),(R Z7402 u95 95),(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,Z7434,(R u1 Z15 1)⟩,⟨Z941,(R Z5034 u126 126),Z941,Z941⟩,⟨(R u53 Z1879 53),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),(R Z6927 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4518 u103 103),(R Z7575 u47 47),(R u65 Z207 65)⟩,⟨Z1123,(R Z5224 u103 103),Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6306,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,Z7072,Z3373,Z3373⟩⟩,⟨⟨Z461,(R (R Z4777 u78 78) u112 112),(R (R Z7727 u46 46) u47 47),Z461⟩,⟨Z1326,(R Z5422 u91 91),Z1326,Z1326⟩,⟨Z2240,(R Z6667 u52 52),Z2240,Z2240⟩,⟨Z3593,Z7190,Z3593,Z3593⟩⟩,⟨⟨Z705,(R (R (R Z4892 u78 78) u114 114) u126 126),Z705,Z705⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5656 u103 103) u112 112),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2649,Z6800,Z2649,Z2649⟩,⟨Z3827,(R (R Z7323 u77 77) u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4166 u114 114),(R (R Z7459 u52 52) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5088 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1955,Z6010,Z1955,Z1955⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z6967 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z280 u78 78),Z4570,(R Z7623 u46 46),(R Z280 u78 78)⟩,⟨Z1158,(R Z5271 u114 114),Z1158,Z1158⟩,⟨(R Z2162 u46 46),(R Z6386 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3425,(R Z7104 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z517,(R (R Z4803 u78 78) u91 91),(R (R Z7766 u47 47) u52 52),Z517⟩,⟨Z1349,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1349,Z1349⟩,⟨(R Z2292 u124 124),(R Z6722 u95 95),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3642,(R Z7225 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z749,(R Z4941 u103 103),Z749,Z749⟩,⟨(R u65 Z1700 65),(R Z5708 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),Z6833,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3863,(R (R Z7353 u77 77) u95 95),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4274,(R (R Z7484 u46 46) u52 52),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z5136 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u127 (R u121 Z3037 121) 127),(R (R Z7005 u46 46) u95 95),(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4668 u112 112) u126 126),(R (R Z7657 u47 47) u95 95),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),(R Z5317 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2182,(R Z6486 u52 52),Z2182,Z2182⟩,⟨Z3495,(R Z7133 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4838 u78 78) u103 103),(R Z7810 u52 52),(R u4 Z560 4)⟩,⟨Z1471,(R (R Z5501 u91 91) u126 126),Z1471,Z1471⟩,⟨Z2379,(R Z6746 u52 52),Z2379,Z2379⟩,⟨Z3721,(R Z7259 u95 95),Z3721,Z3721⟩⟩,⟨⟨(R Z784 u32 32),Z4967,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1765,Z1765⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6867 u52 52),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨(R Z3984 u78 78),(R (R Z7384 u46 46) u77 77),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4362 u91 91) u126 126),(R Z7533 u95 95),(R u68 Z165 68)⟩,⟨Z1100,(R Z5173 u112 112),Z1100,Z1100⟩,⟨(R u56 Z2044 56),(R Z6218 u46 46),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7053 u77 77),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4751 u78 78),Z7692,(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R (R Z5367 u103 103) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R (R Z6585 u46 46) u95 95),Z2221,Z2221⟩,⟨Z3550,(R Z7165 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z603,(R Z4860 u78 78),(R (R Z7844 u46 46) u52 52),Z603⟩,⟨Z1517,Z5551,Z1517,Z1517⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6774 u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3762,(R Z7293 u77 77),Z3762,Z3762⟩⟩,⟨⟨Z885,(R Z5003 u103 103),Z885,Z885⟩,⟨(R u4 Z1827 4),(R Z5781 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R Z6901 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4028 u78 78) u114 114),(R Z7409 u52 52),(R (R Z4028 u78 78) u114 114),(R (R Z4028 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4096 u112 112),(R Z7440 u46 46),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R Z5042 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1888 53),Z5958,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4536 u103 103),(R Z7586 u52 52),(R Z225 u77 77)⟩,⟨Z1127,(R Z5247 u103 103),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z6326,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7078 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z476,(R (R Z4784 u78 78) u91 91),(R Z7736 u95 95),Z476⟩,⟨Z1331,(R Z5444 u91 91),Z1331,Z1331⟩,⟨(R u60 Z2245 60),(R Z6678 u47 47),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3603,Z7195,Z3603,Z3603⟩⟩,⟨⟨Z710,Z4913,Z710,Z710⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5663,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2661,(R Z6809 u95 95),Z2661,Z2661⟩,⟨Z3831,(R (R Z7330 u52 52) u77 77),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4196 u91 91),(R Z7466 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5093 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z6034,Z1962,Z1962⟩,⟨(R u57 Z2953 57),(R Z6973 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z302,(R Z4594 u112 112),(R Z7639 u46 46),Z302⟩,⟨Z1174,(R Z5283 u126 126),Z1174,Z1174⟩,⟨Z2167,Z6426,Z2167,Z2167⟩,⟨Z3441,(R Z7114 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z532,(R (R (R Z4807 u78 78) u91 91) u114 114),(R (R Z7784 u47 47) u95 95),Z532⟩,⟨Z1367,(R Z5473 u91 91),Z1367,Z1367⟩,⟨(R (R Z2316 u46 46) u47 47),Z6734,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3675,(R Z7236 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),Z4947,(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨Z1726,(R Z5712 u103 103),Z1726,Z1726⟩,⟨(R u117 Z2737 117),(R Z6839 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3873,(R (R Z7359 u47 47) u77 77),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4290 u114 114),(R Z7508 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R Z5142 u103 103) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1981,Z6130,Z1981,Z1981⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7020 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4734 u78 78),(R Z7664 u47 47),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5325 u91 91) u126 126),Z1235,Z1235⟩,⟨Z2186,Z6514,Z2186,Z2186⟩,⟨Z3505,(R (R Z7141 u46 46) u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4842 u78 78) u112 112),(R Z7821 u52 52),(R u4 Z566 4)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5524,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u127 Z2439 127),Z6758,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3732,(R (R Z7263 u52 52) u95 95),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z814 1),Z4971,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5753,Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R Z6874 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z4002 u78 78),(R (R Z7389 u47 47) u77 77),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4378 u103 103),(R Z7542 u46 46),(R u68 Z169 68)⟩,⟨Z1107,Z5194,Z1107,Z1107⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6246 u77 77),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3317,(R Z7058 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4757 u78 78) u103 103),(R Z7699 u95 95),(R u1 Z392 1)⟩,⟨Z1300,(R Z5383 u112 112),Z1300,Z1300⟩,⟨Z2225,(R Z6638 u46 46),Z2225,Z2225⟩,⟨Z3570,(R Z7173 u77 77),Z3570,Z3570⟩⟩,⟨⟨Z620,(R Z4868 u78 78),Z620,Z620⟩,⟨(R Z1521 u32 32),(R Z5557 u126 126),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6780,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3778,(R Z7297 u77 77),Z3778,Z3778⟩⟩,⟨⟨Z901,(R Z5007 u103 103),Z901,Z901⟩,⟨(R u68 Z1848 68),(R (R Z5796 u112 112) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 (R u117 Z2847 117) 127),(R Z6908 u95 95),(R u127 (R u117 Z2847 117) 127),(R u127 (R u117 Z2847 117) 127)⟩,⟨Z4051,Z7418,Z4051,Z4051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4063 u91 91),Z7424,(R u1 Z8 1)⟩,⟨(R Z916 u114 114),(R Z5015 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1859 68),(R Z5809 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6915 u52 52),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z4392,(R Z7555 u52 52),(R u68 Z174 68)⟩,⟨Z1115,(R Z5210 u91 91),Z1115,Z1115⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6274 u77 77),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3341,(R (R Z7064 u46 46) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4766 u78 78) u126 126),(R Z7709 u47 47),(R u65 Z421 65)⟩,⟨Z1313,(R Z5398 u112 112),Z1313,Z1313⟩,⟨Z2233,(R Z6657 u46 46),Z2233,Z2233⟩,⟨Z3581,(R Z7181 u77 77),Z3581,Z3581⟩⟩,⟨⟨Z657,(R (R Z4876 u78 78) u112 112),Z657,Z657⟩,⟨Z1564,(R Z5567 u112 112),Z1564,Z1564⟩,⟨(R Z2634 u52 52),Z6787,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R (R Z7303 u46 46) u77 77),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4116 u126 126),(R Z7449 u46 46),(R u65 Z28 65)⟩,⟨Z970,Z5064,Z970,Z970⟩,⟨(R u117 Z1917 117),Z5978,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2942 121),(R Z6942 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z251,Z4558,(R (R Z7602 u47 47) u95 95),Z251⟩,⟨Z1135,(R Z5259 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R Z6342 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z7086 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R Z491 u78 78),(R Z4791 u78 78),(R Z7755 u46 46),(R Z491 u78 78)⟩,⟨Z1338,(R (R Z5452 u91 91) u126 126),Z1338,Z1338⟩,⟨(R u60 Z2259 60),(R (R Z6691 u46 46) u47 47),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3613,(R Z7200 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z719,Z4923,Z719,Z719⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5672,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6819,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3840,(R Z7338 u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4227 u112 112),(R Z7475 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5104 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1967,Z6058,Z1967,Z1967⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6990 u52 52),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4621 u112 112),Z7646,(R Z329 u103 103)⟩,⟨(R Z1180 u95 95),(R Z5293 u112 112),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨Z3470,Z7123,Z3470,Z3470⟩⟩,⟨⟨(R Z545 u91 91),(R Z4816 u78 78),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z545 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5482 u91 91) u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2323,(R Z6739 u95 95),Z2323,Z2323⟩,⟨Z3686,(R Z7248 u95 95),Z3686,Z3686⟩⟩,⟨⟨Z765,(R Z4956 u91 91),Z765,Z765⟩,⟨Z1740,(R Z5720 u103 103),Z1740,Z1740⟩,⟨(R u117 Z2744 117),(R Z6846 u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3878,(R (R (R Z7367 u47 47) u77 77) u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4326 u91 91) u103 103),(R Z7518 u46 46),(R u4 Z157 4)⟩,⟨Z1070,(R Z5158 u112 112),Z1070,Z1070⟩,⟨Z2030,(R Z6154 u46 46),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7028 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4740 u78 78) u103 103),(R Z7678 u46 46),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R Z5352 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨Z3540,(R Z7156 u52 52),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4850 u78 78) u103 103),(R Z7833 u46 46),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z5535 u103 103) u112 112),Z1500,Z1500⟩,⟨Z2472,(R Z6766 u77 77),Z2472,Z2472⟩,⟨Z3739,(R Z7280 u47 47),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),(R Z5762 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2789 117),(R Z6885 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4016 u78 78),Z7399,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R Z7430 u46 46),(R u1 Z12 1)⟩,⟨Z935,(R Z5023 u114 114),Z935,Z935⟩,⟨(R u68 Z1864 68),(R (R Z5826 u114 114) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R Z6922 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4414 u126 126),(R (R Z7562 u46 46) u52 52),(R u1 Z186 1)⟩,⟨Z1120,(R (R Z5215 u91 91) u112 112),Z1120,Z1120⟩,⟨(R u57 Z2091 57),Z6294,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4773 u78 78) u103 103),(R Z7721 u52 52),(R Z436 u77 77)⟩,⟨Z1320,(R Z5410 u126 126),Z1320,Z1320⟩,⟨Z2237,(R Z6662 u47 47),Z2237,Z2237⟩,⟨Z3586,(R (R Z7185 u47 47) u77 77),Z3586,Z3586⟩⟩,⟨⟨Z664,(R (R (R Z4883 u78 78) u112 112) u114 114),Z664,Z664⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z5579 u126 126),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2646,(R Z6791 u52 52),Z2646,Z2646⟩,⟨Z3806,(R Z7310 u77 77),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4134,(R Z7456 u95 95),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5081 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1948 u46 46),Z5998,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2946,(R Z6957 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R Z275 u78 78),(R Z4564 u112 112),(R Z7619 u46 46),(R Z275 u78 78)⟩,⟨Z1151,(R (R Z5266 u103 103) u126 126),Z1151,Z1151⟩,⟨Z2151,Z6377,Z2151,Z2151⟩,⟨Z3420,(R Z7092 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z512,(R (R Z4797 u78 78) u126 126),(R Z7760 u47 47),Z512⟩,⟨Z1344,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1344,Z1344⟩,⟨(R (R Z2289 u112 112) u124 124),Z6716,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3635,Z7220,Z3635,Z3635⟩⟩,⟨⟨Z736,(R Z4935 u126 126),Z736,Z736⟩,⟨(R u65 Z1692 65),(R Z5688 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z6826 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3860,(R Z7347 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4254 u91 91),(R Z7480 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5113 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,(R Z6086 u46 46),Z1971,Z1971⟩,⟨(R u57 Z3014 57),(R Z6999 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z334,(R (R Z4650 u112 112) u114 114),(R Z7650 u52 52),Z334⟩,⟨(R u56 Z1189 56),(R Z5313 u91 91),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2179,Z6474,Z2179,Z2179⟩,⟨Z3489,(R Z7128 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4820 u78 78) u114 114),(R Z7805 u47 47),(R u4 Z554 4)⟩,⟨Z1461,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1461,Z1461⟩,⟨(R (R Z2345 u77 77) u125 125),Z6743,(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,⟨Z3716,(R Z7254 u47 47),Z3716,Z3716⟩⟩,⟨⟨Z780,(R (R Z4960 u91 91) u114 114),Z780,Z780⟩,⟨(R Z1761 u114 114),(R (R Z5730 u103 103) u126 126),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2751 117),(R (R Z6853 u47 47) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3978 u78 78),(R (R Z7380 u47 47) u77 77),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4342 u91 91) u112 112),(R Z7527 u46 46),(R u68 Z162 68)⟩,⟨Z1090,(R Z5165 u112 112),Z1090,Z1090⟩,⟨(R u56 Z2036 56),Z6186,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7046,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4745 u78 78) u114 114),(R (R Z7685 u47 47) u52 52),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5361 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6562 u52 52),Z2216,Z2216⟩,⟨Z3546,(R Z7161 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4854 u78 78) u103 103),(R (R Z7838 u46 46) u52 52),(R u68 Z590 68)⟩,⟨Z1508,(R Z5544 u112 112),Z1508,Z1508⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6770 u77 77) u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3759,(R (R Z7287 u46 46) u47 47),Z3759,Z3759⟩⟩,⟨⟨Z864,(R Z4996 u114 114),Z864,Z864⟩,⟨Z1818,(R (R Z5772 u112 112) u126 126),Z1818,Z1818⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6892 u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7403,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R Z7435 u95 95),(R u1 Z17 1)⟩,⟨Z942,(R (R Z5036 u112 112) u114 114),Z942,Z942⟩,⟨(R u53 Z1883 53),(R (R Z5845 u112 112) u126 126),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2929 57),(R (R Z6928 u46 46) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4520 u103 103),(R Z7576 u52 52),(R u65 Z208 65)⟩,⟨Z1124,(R Z5228 u112 112),Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6310,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3375,(R Z7073 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z462,(R (R Z4778 u78 78) u114 114),(R (R Z7728 u46 46) u52 52),Z462⟩,⟨Z1328,(R (R Z5424 u91 91) u112 112),Z1328,Z1328⟩,⟨Z2241,(R Z6673 u46 46),Z2241,Z2241⟩,⟨Z3594,Z7191,Z3594,Z3594⟩⟩,⟨⟨Z706,(R (R Z4896 u78 78) u126 126),Z706,Z706⟩,⟨(R u96 Z1643 96),(R (R Z5657 u103 103) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2658,(R Z6802 u46 46),Z2658,Z2658⟩,⟨Z3828,(R Z7327 u77 77),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4182 u126 126),Z7462,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5090 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,(R Z6014 u46 46),Z1957,Z1957⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6968 u47 47),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z281,(R Z4582 u126 126),(R (R Z7627 u46 46) u47 47),Z281⟩,⟨Z1161,(R Z5275 u126 126),Z1161,Z1161⟩,⟨Z2163,(R Z6390 u47 47),Z2163,Z2163⟩,⟨Z3427,(R Z7105 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z520,(R (R Z4804 u78 78) u91 91),(R (R Z7779 u47 47) u95 95),Z520⟩,⟨Z1358,(R (R Z5466 u91 91) u112 112),Z1358,Z1358⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6727 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3644,Z7228,Z3644,Z3644⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),Z4943,(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1706,(R Z5709 u103 103),Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6834,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3864,(R Z7356 u77 77),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4278,(R (R Z7486 u47 47) u52 52),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R Z5138 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u121 Z3039 121),(R (R Z7006 u47 47) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4674 u114 114),(R (R Z7658 u52 52) u95 95),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R Z5318 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2183,Z6494,Z2183,Z2183⟩,⟨Z3498,(R Z7134 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z561 4),(R Z4839 u78 78),(R (R Z7812 u46 46) u47 47),(R u4 Z561 4)⟩,⟨Z1472,(R Z5521 u103 103),Z1472,Z1472⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6749,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3722,(R Z7260 u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u96 Z790 96),(R Z4968 u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1771,(R (R Z5738 u103 103) u114 114),Z1771,Z1771⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6870 u46 46),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7385 u47 47) u77 77),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4363 u91 91) u126 126),(R (R Z7535 u46 46) u95 95),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z5176 u112 112) u126 126),Z1101,Z1101⟩,⟨(R u56 Z2046 56),(R Z6222 u47 47),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7055 u77 77),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4752 u78 78),(R Z7693 u46 46),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5371 u103 103) u126 126),Z1288,Z1288⟩,⟨Z2222,(R (R Z6586 u46 46) u95 95),Z2222,Z2222⟩,⟨Z3563,(R (R Z7167 u46 46) u47 47),Z3563,Z3563⟩⟩,⟨⟨Z607,(R (R Z4861 u78 78) u112 112),(R (R Z7846 u47 47) u52 52),Z607⟩,⟨Z1518,(R Z5552 u112 112),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6775 u46 46) u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3763,(R Z7294 u77 77),Z3763,Z3763⟩⟩,⟨⟨Z888,(R Z5004 u103 103),Z888,Z888⟩,⟨(R u4 Z1831 4),(R Z5789 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4032 u78 78),Z7412,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u114 114),(R Z7442 u52 52),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5045 u114 114) u126 126),Z966,Z966⟩,⟨(R u117 Z1903 117),Z5962,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),Z6936,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z228,(R (R Z4545 u103 103) u126 126),(R Z7588 u95 95),Z228⟩,⟨Z1128,Z5248,Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z6329,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z7079 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z482,(R Z4785 u78 78),(R (R Z7737 u46 46) u95 95),Z482⟩,⟨Z1334,(R Z5445 u91 91),Z1334,Z1334⟩,⟨(R u60 Z2248 60),(R Z6679 u47 47),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3606,Z7196,Z3606,Z3606⟩⟩,⟨⟨Z711,(R Z4914 u112 112),Z711,Z711⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5664,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2665,Z6813,Z2665,Z2665⟩,⟨Z3832,(R Z7332 u77 77),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4198,(R Z7470 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5094 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z6038 u77 77),Z1963,Z1963⟩,⟨(R u57 Z2955 57),Z6976,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z303,(R Z4595 u112 112),(R Z7641 u52 52),Z303⟩,⟨(R Z1176 u95 95),(R Z5285 u112 112),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2169,(R Z6434 u46 46),Z2169,Z2169⟩,⟨Z3443,(R Z7115 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4808 u78 78) u91 91),(R (R Z7785 u52 52) u95 95),(R Z540 u91 91)⟩,⟨Z1394,(R (R Z5474 u91 91) u112 112),Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u47 47),Z6735,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3680,Z7238,Z3680,Z3680⟩⟩,⟨⟨(R Z756 u95 95),(R Z4950 u126 126),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1729,(R (R Z5715 u103 103) u126 126),Z1729,Z1729⟩,⟨(R u117 Z2738 117),Z6842,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3874,(R (R Z7360 u52 52) u77 77),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4294,(R Z7509 u47 47),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z5146 u103 103) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7023 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4735 u78 78),(R Z7670 u47 47),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R Z5329 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z6517 u46 46),Z2187,Z2187⟩,⟨Z3530,(R (R Z7142 u47 47) u95 95),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4843 u78 78) u114 114),(R Z7823 u46 46),(R u68 Z574 68)⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),(R Z5525 u112 112),(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z1496 u77 77) u95 95) u125 125)⟩,⟨Z2440,Z6759,Z2440,Z2440⟩,⟨Z3733,Z7267,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z825 1),(R Z4972 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,(R Z5754 u112 112),Z1793,Z1793⟩,⟨(R u53 Z2760 53),(R Z6875 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R (R Z4006 u78 78) u103 103),(R (R Z7390 u52 52) u77 77),(R (R Z4006 u78 78) u103 103),(R (R Z4006 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4380 u103 103),(R Z7543 u47 47),(R u68 Z170 68)⟩,⟨Z1108,(R Z5197 u103 103),Z1108,Z1108⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6254 u77 77),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3323,(R (R Z7059 u77 77) u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z395 1),(R Z4759 u78 78),(R (R Z7701 u46 46) u95 95),(R u1 Z395 1)⟩,⟨Z1302,(R Z5388 u126 126),Z1302,Z1302⟩,⟨Z2226,(R Z6641 u47 47),Z2226,Z2226⟩,⟨Z3574,(R Z7175 u77 77),Z3574,Z3574⟩⟩,⟨⟨Z624,(R (R Z4869 u78 78) u112 112),Z624,Z624⟩,⟨(R u96 Z1527 96),(R Z5559 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2581 u52 52),Z6781,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3780,(R (R Z7298 u77 77) u95 95),Z3780,Z3780⟩⟩,⟨⟨Z911,(R (R Z5010 u103 103) u126 126),Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z5797 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2869 56),Z6911,(R u56 Z2869 56),(R u56 Z2869 56)⟩,⟨Z4056,(R Z7419 u46 46),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4064 u91 91),(R Z7425 u95 95),(R u1 Z9 1)⟩,⟨Z917,Z5016,Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R Z5817 u112 112) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),(R Z6917 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z175,(R Z4394 u112 112),(R Z7557 u46 46),Z175⟩,⟨Z1116,(R (R Z5211 u91 91) u103 103),Z1116,Z1116⟩,⟨Z2083,(R (R Z6277 u46 46) u77 77),Z2083,Z2083⟩,⟨Z3351,(R (R Z7065 u47 47) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4769 u78 78) u91 91),(R Z7715 u47 47),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5401 u112 112) u126 126),Z1316,Z1316⟩,⟨Z2234,(R Z6658 u46 46),Z2234,Z2234⟩,⟨Z3582,(R Z7182 u77 77),Z3582,Z3582⟩⟩,⟨⟨Z658,(R (R Z4877 u78 78) u114 114),Z658,Z658⟩,⟨Z1565,(R (R Z5570 u112 112) u126 126),Z1565,Z1565⟩,⟨(R Z2635 u52 52),Z6788,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3792,(R (R Z7304 u47 47) u77 77),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4122,(R Z7450 u47 47),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z5074,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u103 103),Z5982,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2943 121),(R Z6943 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z258,(R Z4561 u112 112),(R (R Z7603 u52 52) u95 95),Z258⟩,⟨Z1137,(R Z5260 u103 103),Z1137,Z1137⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨Z3415,Z7087,Z3415,Z3415⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4792 u78 78) u112 112),(R Z7756 u47 47),(R Z492 u78 78)⟩,⟨Z1339,(R (R Z5454 u91 91) u103 103),Z1339,Z1339⟩,⟨Z2264,(R (R Z6694 u46 46) u52 52),Z2264,Z2264⟩,⟨Z3620,Z7209,Z3620,Z3620⟩⟩,⟨⟨Z722,(R Z4926 u103 103),Z722,Z722⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5673 u112 112),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6823,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3854,(R (R Z7339 u46 46) u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4230 u114 114),(R Z7476 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z5106,Z1018,Z1018⟩,⟨Z1968,(R Z6066 u95 95),Z1968,Z1968⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6992 u95 95),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4622 u112 112),Z7647,(R Z330 u103 103)⟩,⟨(R Z1181 u95 95),(R (R Z5296 u112 112) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2176,Z6469,Z2176,Z2176⟩,⟨Z3471,(R Z7124 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z546,(R Z4817 u78 78),(R (R (R Z7792 u46 46) u52 52) u95 95),Z546⟩,⟨Z1447,(R (R Z5486 u91 91) u126 126),Z1447,Z1447⟩,⟨Z2326,Z6740,Z2326,Z2326⟩,⟨Z3708,Z7251,Z3708,Z3708⟩⟩,⟨⟨Z767,(R Z4957 u91 91),Z767,Z767⟩,⟨Z1743,(R (R Z5723 u103 103) u126 126),Z1743,Z1743⟩,⟨(R u117 Z2745 117),(R Z6850 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3879,(R (R (R Z7368 u52 52) u77 77) u95 95),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4327 u91 91) u103 103),(R Z7520 u52 52),(R u4 Z158 4)⟩,⟨Z1076,(R Z5159 u114 114),Z1076,Z1076⟩,⟨Z2032,(R Z6162 u52 52),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7031 u46 46) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4742 u78 78),(R Z7679 u47 47),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),Z5354,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),Z6546,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3542,Z7158,Z3542,Z3542⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4851 u78 78) u103 103),(R Z7834 u47 47),(R u68 Z586 68)⟩,⟨Z1505,(R (R Z5536 u103 103) u114 114),Z1505,Z1505⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6767 u77 77),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3741,(R Z7281 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z851 65),Z4992,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5766 u126 126),Z1815,Z1815⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),Z6886,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,⟨(R Z4018 u78 78),Z7400,(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4078 u103 103),(R Z7431 u47 47),(R u1 Z13 1)⟩,⟨Z938,(R Z5027 u126 126),Z938,Z938⟩,⟨Z1871,(R Z5830 u126 126),Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R (R Z6923 u77 77) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4486 u112 112),Z7568,(R u1 Z193 1)⟩,⟨Z1121,(R (R Z5216 u91 91) u114 114),Z1121,Z1121⟩,⟨(R u57 Z2093 57),Z6298,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩,⟨⟨Z440,(R Z4775 u78 78),(R Z7723 u46 46),Z440⟩,⟨Z1322,(R Z5419 u91 91),Z1322,Z1322⟩,⟨Z2238,(R Z6665 u52 52),Z2238,Z2238⟩,⟨Z3589,(R (R Z7186 u52 52) u77 77),Z3589,Z3589⟩⟩,⟨⟨Z666,(R (R Z4884 u78 78) u112 112),Z666,Z666⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5653 u103 103),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2647,Z6796,Z2647,Z2647⟩,⟨Z3823,(R (R Z7316 u46 46) u77 77),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4150,(R (R Z7457 u46 46) u95 95),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z5083,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z6002,Z1952,Z1952⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6961,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4566 u114 114),(R Z7620 u47 47),(R Z276 u78 78)⟩,⟨Z1153,Z5268,Z1153,Z1153⟩,⟨(R Z2157 u46 46),Z6378,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3422,(R Z7093 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z514,(R (R Z4799 u78 78) u91 91),(R (R Z7763 u46 46) u47 47),Z514⟩,⟨Z1346,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1346,Z1346⟩,⟨(R Z2290 u112 112),Z6718,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3637,Z7221,Z3637,Z3637⟩⟩,⟨⟨Z738,(R Z4937 u91 91),Z738,Z738⟩,⟨(R u65 Z1694 65),(R (R Z5691 u112 112) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R Z6827 u52 52),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3861,(R (R Z7349 u46 46) u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4258,(R Z7481 u52 52),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5129,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,(R Z6094 u52 52),Z1972,Z1972⟩,⟨(R u57 Z3015 57),(R Z7003 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4652 u112 112) u114 114),(R Z7654 u95 95),(R u4 Z335 4)⟩,⟨(R u56 Z1198 56),(R Z5315 u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2180,(R Z6478 u46 46),Z2180,Z2180⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z555 4),(R Z4821 u78 78),(R Z7806 u52 52),(R u4 Z555 4)⟩,⟨Z1469,(R (R Z5494 u91 91) u114 114),Z1469,Z1469⟩,⟨(R (R Z2346 u77 77) u125 125),(R Z6744 u46 46),(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,⟨Z3718,(R Z7255 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R Z781 u32 32),(R Z4961 u91 91),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1762 u114 114),(R (R (R Z5732 u103 103) u112 112) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6859 u46 46),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨(R Z3980 u78 78),(R (R Z7381 u52 52) u77 77),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4346 u91 91) u114 114),(R Z7528 u47 47),(R u68 Z163 68)⟩,⟨Z1093,(R Z5170 u126 126),Z1093,Z1093⟩,⟨(R u56 Z2038 56),Z6206,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7047,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4746 u78 78),(R Z7688 u95 95),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5364 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6578 u95 95),Z2219,Z2219⟩,⟨Z3547,(R Z7163 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4857 u78 78) u103 103) u126 126),(R (R Z7840 u47 47) u52 52),(R u68 Z592 68)⟩,⟨Z1509,(R Z5545 u114 114),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6772 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3760,(R (R Z7288 u46 46) u52 52),Z3760,Z3760⟩⟩,⟨⟨Z879,(R Z5000 u126 126),Z879,Z879⟩,⟨(R u4 Z1822 4),(R Z5774 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6895,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7405,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4094 u112 112),Z7438,(R u1 Z18 1)⟩,⟨Z950,(R Z5037 u112 112),Z950,Z950⟩,⟨(R u53 Z1885 53),(R (R Z5855 u114 114) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2930 121),(R (R Z6929 u47 47) u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4526 u103 103) u112 112),Z7578,(R u65 Z213 65)⟩,⟨Z1125,Z5230,Z1125,Z1125⟩,⟨(R u121 Z2115 121),(R Z6314 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,Z7076,Z3376,Z3376⟩⟩,⟨⟨Z464,(R Z4779 u78 78),(R (R Z7730 u47 47) u52 52),Z464⟩,⟨Z1329,(R (R Z5429 u91 91) u126 126),Z1329,Z1329⟩,⟨Z2242,(R Z6674 u46 46),Z2242,Z2242⟩,⟨Z3595,Z7192,Z3595,Z3595⟩⟩,⟨⟨Z707,Z4905,Z707,Z707⟩,⟨(R u96 Z1644 96),(R Z5658 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2659,(R Z6803 u47 47),Z2659,Z2659⟩,⟨Z3829,(R (R Z7328 u46 46) u77 77),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,Z7463,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5091 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,(R Z6018 u47 47),Z1959,Z1959⟩,⟨(R u57 Z2951 57),(R Z6969 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z290,Z4590,Z7633,Z290⟩,⟨Z1165,(R Z5278 u112 112),Z1165,Z1165⟩,⟨Z2164,(R Z6394 u52 52),Z2164,Z2164⟩,⟨Z3428,Z7108,Z3428,Z3428⟩⟩,⟨⟨Z523,(R (R Z4805 u78 78) u91 91),(R Z7782 u95 95),Z523⟩,⟨Z1363,(R (R Z5467 u91 91) u114 114),Z1363,Z1363⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6732 u77 77),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3645,(R Z7229 u95 95),Z3645,Z3645⟩⟩,⟨⟨(R Z753 u77 77),(R Z4945 u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1712,(R (R Z5710 u103 103) u112 112),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z6835 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3866,(R Z7357 u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4282,Z7502,(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R Z5139 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R u60 Z3068 60),(R (R Z7007 u52 52) u95 95),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4686 u114 114) u126 126),Z7662,(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R (R Z5320 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2184,Z6506,Z2184,Z2184⟩,⟨Z3501,(R Z7135 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z563 4),(R Z4840 u78 78),(R (R Z7813 u46 46) u52 52),(R u4 Z563 4)⟩,⟨Z1473,Z5522,Z1473,Z1473⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6751,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3727,(R (R Z7261 u46 46) u95 95),Z3727,Z3727⟩⟩,⟨⟨(R u96 Z792 96),Z4969,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1782,(R (R (R Z5741 u103 103) u114 114) u126 126),Z1782,Z1782⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6871 u47 47),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨(R Z3994 u78 78),(R (R Z7386 u52 52) u77 77),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4364 u91 91) u126 126),(R (R Z7536 u47 47) u95 95),(R u68 Z167 68)⟩,⟨Z1103,(R (R Z5181 u114 114) u126 126),Z1103,Z1103⟩,⟨(R u56 Z2047 56),(R Z6226 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7056 u77 77),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z387,(R (R Z4753 u78 78) u91 91),(R Z7694 u47 47),Z387⟩,⟨Z1290,Z5373,Z1290,Z1290⟩,⟨Z2223,(R (R Z6594 u52 52) u95 95),Z2223,Z2223⟩,⟨Z3566,(R (R Z7168 u46 46) u52 52),Z3566,Z3566⟩⟩,⟨⟨Z609,(R (R Z4862 u78 78) u114 114),(R (R (R Z7849 u46 46) u47 47) u52 52),Z609⟩,⟨Z1519,(R Z5553 u114 114),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6776 u47 47) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3775,(R Z7295 u77 77),Z3775,Z3775⟩⟩,⟨⟨Z892,(R (R Z5005 u103 103) u112 112),Z892,Z892⟩,⟨(R u4 Z1833 4),(R Z5790 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u127 (R u117 Z2843 117) 127),Z6904,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩,⟨(R (R Z4042 u78 78) u126 126),(R Z7414 u95 95),(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u114 114),(R Z7444 u95 95),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R Z5049 u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),(R Z5966 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2936 121),(R Z6937 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z248,(R (R Z4546 u103 103) u126 126),(R Z7593 u46 46),Z248⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,(R Z7080 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z487 u78 78),(R Z4787 u78 78),(R (R Z7738 u47 47) u95 95),(R Z487 u78 78)⟩,⟨Z1335,(R Z5446 u91 91),Z1335,Z1335⟩,⟨(R u60 Z2250 60),(R Z6682 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3609,Z7197,Z3609,Z3609⟩⟩,⟨⟨Z713,(R Z4919 u126 126),Z713,Z713⟩,⟨(R u96 Z1649 96),(R Z5665 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6814 u46 46),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3833,(R Z7333 u77 77),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4210 u103 103),(R Z7471 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5095 u91 91) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1964,Z6042,Z1964,Z1964⟩,⟨(R u57 Z2956 57),Z6977,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z315,(R Z4598 u114 114),(R Z7643 u95 95),Z315⟩,⟨(R Z1177 u95 95),Z5287,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2171,(R Z6442 u52 52),Z2171,Z2171⟩,⟨Z3446,(R Z7116 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z541,(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z7787 u46 46) u95 95),Z541⟩,⟨(R u60 Z1398 60),(R Z5476 u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6736,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3682,Z7242,Z3682,Z3682⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z4952 u91 91),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨Z1734,(R Z5717 u103 103),Z1734,Z1734⟩,⟨(R u117 Z2740 117),Z6843,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3875,(R (R Z7364 u77 77) u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4306 u126 126),(R Z7510 u52 52),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z5150 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1998 u47 47),Z6142,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7024 u47 47),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4736 u78 78) u91 91),(R Z7674 u46 46),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5332,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z6518 u46 46),Z2188,Z2188⟩,⟨Z3534,(R (R Z7143 u52 52) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z577 68),(R Z4844 u78 78),(R Z7824 u47 47),(R u68 Z577 68)⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),(R Z5530 u126 126),(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩,⟨(R u127 Z2443 127),(R Z6760 u46 46),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3735,(R Z7275 u47 47),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z840 65),(R Z4973 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z5755 u114 114),Z1799,Z1799⟩,⟨(R u53 Z2761 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R (R Z7392 u46 46) u47 47) u77 77),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4382,(R Z7549 u47 47),(R u68 Z171 68)⟩,⟨Z1110,(R Z5201 u112 112),Z1110,Z1110⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6257 u77 77) u95 95),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3331,(R Z7061 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z396 1),(R Z4760 u78 78),(R (R Z7702 u47 47) u95 95),(R u1 Z396 1)⟩,⟨Z1305,(R Z5390 u112 112),Z1305,Z1305⟩,⟨Z2228,(R Z6642 u47 47),Z2228,Z2228⟩,⟨Z3575,(R Z7176 u77 77),Z3575,Z3575⟩⟩,⟨⟨Z653,(R (R Z4870 u78 78) u114 114),Z653,Z653⟩,⟨(R u96 Z1528 96),(R Z5560 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2582 u52 52),Z6782,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3784,(R Z7300 u77 77),Z3784,Z3784⟩⟩,⟨⟨(R Z913 u114 114),Z5012,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1853 68),(R (R Z5800 u112 112) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2875 56),Z6912,(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z4058,(R Z7420 u47 47),Z4058,Z4058⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33151 ok33151)
