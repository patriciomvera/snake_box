import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25259 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7516553223) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 1035926877858742324) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 8560145011103226118156) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992432) (lf 6936768496512700645414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403045515) (lf 112160789856310) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 102262635364410) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791199888) (lf 828744798566531092) (lf 114912791199888) (lf 114912791199888)) (node (lf 141304358887615) (lf 7305766438277950718008) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1243022085866012676) (lf 7516635180) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120639543) (lf 1022431474152505358) (lf 8120639543) (lf 8120639543)) (node (lf 6241869901) (lf 7674566193072293806102) (lf 6241869901) (lf 6241869901)) (node (lf 3440943) (lf 1044957173300133968) (lf 3440943) (lf 3440943))) (node (node (lf 122606218076303) (lf 837765196256067630) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094107681) (lf 972878681226281016) (lf 4094107681) (lf 4094107681)) (node (lf 62129454227497) (lf 6789194540624220913696) (lf 62129454227497) (lf 62129454227497)) (lf 3514795))) (node (node (node (lf 1204363) (lf 927853682484691020) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1035940071326974006) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 6789077437138304417806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023635) (lf 6936804530807277813808) (lf 2023635) (lf 2023635))) (node (node (lf 9961593089371192508422) (lf 927853684028194892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318457376912) (lf 112158240014412) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569875) (lf 122056528363540) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 8560226100085774745656) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 1035940071326973996) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 127558583386132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144036915261587614) (lf 7969786155846221561878) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3359035)) (node (node (lf 10805829777) (lf 1035923579323858990) (lf 10805829777) (lf 10805829777)) (node (lf 1613893) (lf 1044959922079203408) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 999900283083882528) (lf 909387) (lf 909387)) (lf 3260781))) (node (node (node (lf 188423) (lf 125353386246244) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 125352379449398) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1153012773601722382) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800631) (lf 855780692398161968) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 126454441377894) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1144031961552978006) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 140749299908628) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 1153030368875036732) (lf 3260687) (lf 3260687))) (node (node (lf 10671579283) (lf 119854284357676) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 1022418281220735008) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 999913476552523798) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 8043618184630142189620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1044912086343385100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986468854513834) (lf 7674728328156437577760) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424633))) (node (node (node (lf 1384583) (lf 126454441230380) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 8043744288718243676218) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 1153024868229808142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248919741) (lf 1153035865627951152) (lf 17248919741) (lf 17248919741))) (node (node (lf 1204243) (lf 837768490630152236) (lf 1204243) (lf 1204243)) (node (lf 103366442524850) (lf 1022405085738827788) (lf 103366442524850) (lf 103366442524850)) (node (lf 8120901657) (lf 140751447654420) (lf 8120901657) (lf 8120901657)) (node (lf 3277083) (lf 122058542121022) (lf 3277083) (lf 3277083))) (node (node (lf 12617728140) (lf 810743597954924590) (lf 12617728140) (lf 12617728140)) (node (lf 69823216672815) (lf 1022413883576811558) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 8560226083593100328986) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 8486430114392524308532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 6789194529629104635916) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 7674638258362913259556) (lf 7584210991) (lf 7584210991)) (lf 10603560967)))) (node (node (node (node (lf 155659) (lf 918833289090400308) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1144013269855305780) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1153035863212032012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312604388730732592) (lf 7674674288259443916838) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624369291) (lf 125354929586230) (lf 13624369291) (lf 13624369291)) (node (lf 3288719401) (lf 8043708269816829296716) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 720660604922314772) (lf 6107619411) (lf 6107619411)) (node (lf 1153061708850118846) (lf 999903583229427768) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10256777027746147745798) (lf 927843783054671916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639513) (lf 140752723230734) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 6493992586751244533782) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 1044953867785830488) (lf 3309873) (lf 3309873))) (node (node (lf 122608365592727) (lf 7896134300734210031662) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441185969646010400) (lf 1022431477239513148) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108807456308923179341512744) (lf 7674638256163890004000) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457381))) (node (node (node (lf 1597587) (lf 1026933973798649934) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 1026933971449659446) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323589) (lf 1153003977508569102) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 7969822198936891752496) (lf 1728691) (lf 1728691))) (node (node (lf 96217938927759) (lf 112160790216780) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 981897975981359182) (lf 1466419) (lf 1466419)) (node (lf 14497235140) (lf 882795691481792532) (lf 14497235140) (lf 14497235140)) (node (lf 3260681) (lf 8560262128882793775160) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 963883575726948396) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 124804636835862) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973352481) (lf 7010591492808599076886) (lf 5973352481) (lf 5973352481)) (lf 3506491)) (node (node (lf 11208532131) (lf 918833285130797108) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 127558584352872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 7674692299359418548256) (lf 614443) (lf 614443)) (lf 3441009))) (node (node (node (lf 1237127) (lf 8053981189) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144040757645852726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 7969786151448175050766) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783975) (lf 7305793455477668479024) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436088337) (lf 810743593928343596) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1035947768579670106) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 122058139172884) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 1153040264479834172) (lf 3227925) (lf 3227925))) (node (node (lf 12550627475) (lf 125351842578476) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 1022431475360464928) (lf 1548475) (lf 1548475)) (node (lf 107598678076773038304280612) (lf 1044957169407819798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 125905424130211) (lf 837768494790950964) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007486173379) (lf 7674521151578461880332) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194605) (lf 936836689597956128) (lf 7584194605) (lf 7584194605)) (lf 3539321))) (node (node (node (lf 1384601) (lf 95668115259438) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 963872582892437562) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 1153030365788028942) (lf 1712209) (lf 1712209)) (node (lf 17181802684) (lf 122057602596912) (lf 17181802684) (lf 17181802684))) (node (node (lf 1812127763) (lf 981883680853491756) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1022418279878557708) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398212635) (lf 17181687828) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260709) (lf 1153049060707205182) (lf 3260709) (lf 3260709))) (node (node (lf 105014166282395) (lf 963865983540707374) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 1044959919260631078) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 6789140497428692369440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067)) (node (node (lf 127005338427555) (lf 8412679166894570913844) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 7969786150348663422988) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 7674674287159932289060) (lf 8523735119) (lf 8523735119)) (lf 102265185058823)))) (node (node (node (node (lf 548883) (lf 98965107114036) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 981886979388424246) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 1153049057351761932) (lf 51132458688525) (lf 51132458688525)) (node (lf 958515) (lf 8560136018197622521894) (lf 958515) (lf 958515))) (node (node (lf 9887797105876965343236) (lf 918836589168787514) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 963882478497087564) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 738678302235164692) (lf 6107586579) (lf 6107586579)) (node (lf 2105598) (lf 8560172056890246201400) (lf 2105598) (lf 2105598))) (node (node (lf 711652314142883974) (lf 1035930175722176556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416614552) (lf 124805710135316) (lf 12416614552) (lf 12416614552)) (node (lf 140202699579599) (lf 8560027923010472411158) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424565) (lf 140753058463836) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 8043744282121173909550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 1022431477910601798) (lf 1597507) (lf 1597507)) (node (lf 128108541542568) (lf 8560081971703559094304) (lf 128108541542568) (lf 128108541542568)) (lf 3457383))) (node (node (node (lf 172037) (lf 113258758340686) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 117655261069366) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697860) (lf 7010483402019495477262) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7852564533) (lf 1153022671488221232) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 117658348355670) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 113257751642190) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 855780690384781332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 140749837140024) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 113257751363628) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 1022425977399590938) (lf 105015911276699) (lf 105015911276699)) (node (lf 193519952724000) (lf 1153022669743390742) (lf 193519952724000) (lf 193519952724000)) (lf 3375425)) (node (node (lf 12013854883) (lf 1026919677798301748) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 6493893502061884063756) (lf 15369543875) (lf 15369543875)) (node (lf 1941707) (lf 7305766425083811184672) (lf 1941707) (lf 1941707)) (lf 3539313))) (node (node (node (lf 204817) (lf 98966650126380) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 8486421110491804434490) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945487) (lf 7674674275065304383502) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543863466164312) (lf 1153029268558086192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456911) (lf 927837185984806956) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 125352379547748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1044938474622779412) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 1153049060572987452) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 126451891093548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 1044959918857977888) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070778040516) (lf 6789194537325686030362) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440973)) (node (node (lf 8412526037914533249156) (lf 8043699249423435006004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 6789122472035066576908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148748914294828) (lf 999917875270189088) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 918833290633904180) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 981886981401952314) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465169) (lf 8560226076996030562318) (lf 5436465169) (lf 5436465169)) (node (lf 14093884496544902529086) (lf 1153049059767681072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 98964099989548) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 124809469067276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584816600607743361050) (lf 7674539171474529533974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 1153035867104346182) (lf 3227943) (lf 3227943))) (node (node (lf 122606352326807) (lf 1144009971319881774) (lf 122606352326807) (lf 122606352326807)) (node (lf 139650796044446) (lf 124806381666352) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243941) (lf 738678305993293856) (lf 62129454243941) (lf 62129454243941)) (lf 3490139)) (node (node (lf 1035923583082487942) (lf 8412697181293080428596) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302214723) (lf 7674674273965792755724) (lf 5302214723) (lf 5302214723)) (node (lf 16040911055) (lf 1153024869706203172) (lf 16040911055) (lf 16040911055)) (lf 10604306552)))) (node (node (node (node (lf 1138823) (lf 113258757996598) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 102262634922038) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 5903633721598635327502) (lf 51132458639373) (lf 51132458639373)) (node (lf 811091) (lf 999903582021468198) (lf 811091) (lf 811091))) (node (node (lf 13758505101) (lf 1035930179480633402) (lf 13758505101) (lf 13758505101)) (node (lf 7583703057) (lf 8486529206778466173004) (lf 7583703057) (lf 7583703057)) (node (lf 1728659) (lf 855771894291628052) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 8560181064089500958776) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 927853678659469356) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 124807857881108) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088654) (lf 6789194535126662774806) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424567)) (node (node (lf 1318945) (lf 981880384332185646) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1022435876628267088) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 7305739403486046912544) (lf 893027) (lf 893027)) (lf 3359083))) (node (node (node (lf 1351813) (lf 119855828107354) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 119854284357686) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 1153009475066789902) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147479) (lf 1153024870511509552) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 125354929684580) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1026938370838528086) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 972874282441244692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326221) (lf 7674701321951836094524) (lf 3326221) (lf 3326221))) (node (node (lf 14564139161) (lf 117655261069356) (lf 14564139161) (lf 14564139161)) (node (lf 846779546229620890) (lf 1022407286104293408) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811043) (lf 855766398747000854) (lf 811043) (lf 811043)) (lf 3522881)) (node (node (lf 55528894275619) (lf 1144013269854765108) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 738667307118788620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 999903581618815008) (lf 1958059) (lf 1958059)) (lf 3539315))) (node (node (node (lf 598057) (lf 113260301500460) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 8412643141396086767674) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 1153022669206519822) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872496542763149099064) (lf 7969930285327948841008) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14026940557) (lf 1035923578652311596) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1022395190134030348) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 936856480001851412) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 999913479236878398) (lf 3293463) (lf 3293463))) (node (node (lf 12684894349) (lf 810743594062610478) (lf 12684894349) (lf 12684894349)) (node (lf 8523341871) (lf 1022420480512458788) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 7674692296060883664922) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 30239724216359) (lf 9371864822732938641460) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 1153009474932572172) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 140748226527264) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 98966650617908) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9371972912422530613306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 122055320895502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141304358953199) (lf 999902483717783608) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161240211) (lf 117653515976748) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 1022405085873045518) (lf 3825655861) (lf 3825655861)) (node (lf 122060489244826) (lf 6493974572352735019030) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 8560262142076933308496) (lf 3440941) (lf 3440941))) (node (node (lf 87421577519247) (lf 8043618181331607306286) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 140749300523056) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243913) (lf 6789149504627947126816) (lf 62129454243913) (lf 62129454243913)) (lf 3375457)) (node (node (lf 3288670247) (lf 8486529193584326639668) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1153022669072302092) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 1153035864822644772) (lf 16040714415) (lf 16040714415)) (lf 113258757996588))))) (node (node (node (node (node (lf 90119) (lf 9060614188) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 1035926878395613236) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1153029266142167052) (lf 13893197963) (lf 13893197963)) (node (lf 111225344864161882050265136) (lf 7674638259462424887334) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11476787339) (lf 113260301500470) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 1144016568390123578) (lf 1450033) (lf 1450033)) (node (lf 14027440272) (lf 936831191234035732) (lf 14027440272) (lf 14027440272)) (node (lf 141304358756543) (lf 7674701319752812838968) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1243022086067363844) (lf 8053506092) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825639449) (lf 124804099964942) (lf 3825639449) (lf 3825639449)) (node (lf 191321265094732) (lf 999887088273063958) (lf 191321265094732) (lf 191321265094732)) (node (lf 3457327) (lf 140752388227152) (lf 3457327) (lf 3457327))) (node (node (lf 122608365592731) (lf 9371783754641110941742) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094042145) (lf 124806918537272) (lf 4094042145) (lf 4094042145)) (node (lf 66527500738633) (lf 6936768493214165762080) (lf 66527500738633) (lf 66527500738633)) (lf 3375461))) (node (node (node (lf 1335435) (lf 1026932874287022156) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 112157702848566) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 7305586271203111387150) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7010591507102250238000) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 963882481047224396) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879694480) (lf 1144026463994839116) (lf 11879694480) (lf 11879694480)) (node (lf 14564352197) (lf 1044923081459761172) (lf 14564352197) (lf 14564352197)) (node (lf 3178761) (lf 1153035866164822072) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 112157702848556) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 1022405086409916438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241853521) (lf 792716003963699222) (lf 6241853521) (lf 6241853521)) (lf 3391803)) (node (node (lf 88521290481808) (lf 1035923579860729902) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505183301) (lf 122060287008856) (lf 55530505183301) (lf 55530505183301)) (node (lf 909355) (lf 8560118000500578123808) (lf 909355) (lf 909355)) (lf 3285391))) (node (node (node (lf 319495) (lf 126451354222599) (lf 319495) (lf 319495)) (node (lf 90671650296583557193433100) (lf 1144039658134208566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920481182758551622) (lf 6789194530728616263694) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7986798679) (lf 999903582692556848) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 10604183664) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 1026940569324912730) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 855785088431357972) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 936852082760745020) (lf 3293455) (lf 3293455))) (node (node (lf 10671579275) (lf 119854821228588) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 1022420480244023328) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 8560226081394077073430) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 8412553066105004310580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 6051207673089068548108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8560172043696106668064) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 1253509) (lf 10604118060) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 8412679170193105797178) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 7674701296663068655630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2097388) (lf 972874282710007856) (lf 2097388) (lf 2097388))) (node (node (lf 1543675923) (lf 918833285130780716) (lf 1543675923) (lf 1543675923)) (node (lf 101167217918116) (lf 1022407284762116108) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564384921) (lf 14898921492) (lf 14564384921) (lf 14564384921)) (node (lf 3178789) (lf 140750239793214) (lf 3178789) (lf 3178789))) (node (node (lf 12617777292) (lf 810743598491795502) (lf 12617777292) (lf 12617777292)) (node (lf 11732696719070832541742) (lf 1022425978204897318) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 131407277777095) (lf 1153035864151556122) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 927840486801653812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 7010555458514021908492) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 1153018272636338212) (lf 8523735143) (lf 8523735143)) (lf 95668115922990)))) (node (node (node (node (lf 286731) (lf 927840488345157684) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 918836583665713206) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 972854491500707852) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 828753597075750950) (lf 974965) (lf 974965))) (node (node (lf 7453250302387237781643) (lf 10604118070) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 8412643151291691417676) (lf 3288719377) (lf 3288719377)) (node (lf 5839151171) (lf 828746997589819412) (lf 5839151171) (lf 5839151171)) (node (lf 1153061708849987774) (lf 8560145035292481929272) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517546404981246148614) (lf 963872580610506796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 124804636262420) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140202699612367) (lf 6789140491931134230550) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 1044957173837004888) (lf 3326257) (lf 3326257))) (node (node (lf 122608365592719) (lf 8412643134799017001006) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441185969645944864) (lf 1022431477373730878) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108608659625) (lf 7969786161343779700768) (lf 128108608659625) (lf 128108608659625)) (lf 3359079))) (node (node (node (lf 1597603) (lf 1035941173053407310) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 113257751363638) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 6125039686479826386958) (lf 114912724033677) (lf 114912724033677)) (node (lf 135255098540210) (lf 828759094633889840) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 113810124972175) (lf 113260301779022) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691421747) (lf 1026933972792016974) (lf 3691421747) (lf 3691421747)) (node (lf 1720516) (lf 792724797103849492) (lf 1720516) (lf 1720516)) (node (lf 3293449) (lf 1153040264211398712) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 981897974504865836) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 124809469149206) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520221225040) (lf 7674674279463350894614) (lf 193520221225040) (lf 193520221225040)) (lf 3522875)) (node (node (lf 11476967587) (lf 927840484519755828) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 17181728990) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 8560136014899087638560) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457393))) (node (node (node (lf 1368199) (lf 8926462064) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 8053981238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945543) (lf 792711605917188110) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114783959) (lf 7674728336952530599984) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436219409) (lf 95661135872044) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 119854821408858) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1044936275599491092) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 122058407903292) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 125352379449388) (lf 12550627467) (lf 12550627467)) (node (lf 1548469) (lf 1022435873407041568) (lf 1548469) (lf 1548469)) (node (lf 107598678076771388835266596) (lf 140752387751958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663)) (node (node (lf 125906229436579) (lf 9371783757939645825076) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 8559964867118130970636) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 999913477223612448) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 756688309946728580) (lf 837765198806204462) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 131403519221903) (lf 8412697184591615311930) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 7969930266636251168782) (lf 5436465229) (lf 5436465229)) (node (lf 1933500) (lf 140749300269104) (lf 1933500) (lf 1933500))) (node (node (lf 3422740499) (lf 1026919677798285356) (lf 3422740499) (lf 3422740499)) (node (lf 34638441930775) (lf 1022421578413490188) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388745191374922) (lf 140753058463764) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3309861) (lf 1153035866970128452) (lf 3309861) (lf 3309861))) (node (node (lf 122606352326811) (lf 1026916379263418414) (lf 122606352326811) (lf 122606352326811)) (node (lf 140200551768223) (lf 828759095103651888) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266394278) (lf 6936714450018637217824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835)) (node (node (lf 783718705347707014) (lf 963869283820683316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 792710506405560332) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 828752497564123172) (lf 8523735087) (lf 8523735087)) (lf 102265185689658)))) (node (node (node (node (lf 548899) (lf 98964972961844) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 1026922976333217846) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 720654007852498958) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 1153024869840420902) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 963872585442574394) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 9371909871923351961676) (lf 7583703085) (lf 7583703085)) (node (lf 1761491) (lf 792721498568917012) (lf 1761491) (lf 1761491)) (node (lf 3162371) (lf 7674737348549831868472) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 102262098051116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 124806381305876) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976598687) (lf 7305658333195195957270) (lf 122609976598687) (lf 122609976598687)) (node (lf 3473717) (lf 140753059430504) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104910) (lf 963865985285799982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4765294659) (lf 124807858061382) (lf 4765294659) (lf 4765294659)) (node (lf 15638249640) (lf 1153018272367902752) (lf 15638249640) (lf 15638249640)) (lf 3506535))) (node (node (node (lf 303109) (lf 1144027564110495822) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 117655797940278) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 7674566188674247294990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 7674692308155511570480) (lf 2023543) (lf 2023543))) (node (node (lf 7600770206283894702214) (lf 1026940572411920474) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959873587) (lf 8412697199984778100822) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 882802288551657492) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 1044957171689521208) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 981902372551442476) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221098) (lf 1022431474957811738) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 827491) (lf 8560136009401529499670) (lf 827491) (lf 827491)) (lf 3408193)) (node (node (lf 12013887651) (lf 1035926877187260468) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 7674485122781442850828) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 7674701306558673305632) (lf 1941675) (lf 1941675)) (lf 3359091))) (node (node (node (lf 335889) (lf 10603642924) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 918836586081779770) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 828740402936217614) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164280) (lf 7674737344151785357360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026940559) (lf 963865983540641836) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 1144039658134306916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 140750105313300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 999907981678657598) (lf 3211543) (lf 3211543))) (node (node (lf 10805797005) (lf 8053981228) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 1022408385884373028) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 8560081968405024210970) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 8412634130898297126964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575865442438) (lf 7010483400919983849484) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1941733) (lf 8560262115688654241824) (lf 1941733) (lf 1941733)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 927840489888661556) (lf 5033271307) (lf 5033271307)) (node (lf 105015105872015) (lf 8486529196882861523002) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 1153035863346249742) (lf 7583965261) (lf 7583965261)) (node (lf 1720444884832141374) (lf 7010609525898806263864) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013723795) (lf 1144013269854748716) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1044959917515800588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388194831515674) (lf 8559982887014198624278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309863) (lf 140752388145222) (lf 3309863) (lf 3309863))) (node (node (lf 105014166282383) (lf 7527109347266800336942) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358201) (lf 1044959919931719728) (lf 4228358201) (lf 4228358201)) (node (lf 66527500755045) (lf 999889287967440928) (lf 66527500755045) (lf 66527500755045)) (lf 3539291)) (node (node (lf 1035923583015338118) (lf 981883682330198068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 828739303424589836) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 8560145024297365651492) (lf 16040911023) (lf 16040911023)) (lf 95666571690028)))) (node (node (node (node (lf 1204359) (lf 9060614198) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1144016568389681206) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 6051207674188580175886) (lf 59929625468941) (lf 59929625468941)) (node (lf 811059) (lf 8560145025396877279270) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 102265185501242) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 1026932872743518284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 882793492458504212) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 7969930289725995352120) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 963882476215304236) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 124808529051668) (lf 34638710399003) (lf 34638710399003)) (node (lf 1004422578034032798) (lf 7010555464011580047382) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473719)) (node (node (lf 270361) (lf 8486529190285791756334) (lf 270361) (lf 270361)) (node (lf 13624729795) (lf 124808529150032) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 7674674284960909033504) (lf 893003) (lf 893003)) (lf 3391851))) (node (node (node (lf 1613957) (lf 1035953267681312868) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 119854821228598) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 6789140487533087719438) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7231979457584931782704) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 125354929750116) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9371972927815693402198) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 96763197653012) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3162383) (lf 855787289467928636) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 117655797940268) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1022408385615937568) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876195) (lf 8560145016600784257046) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 29140078370853) (lf 7527109350565335220276) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 792710503452540940) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859787) (lf 8560145022098342395936) (lf 1859787) (lf 1859787)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 117658348077100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957880799342247591950) (lf 8486430117691059191866) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405532684431) (lf 7674692289463813898254) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040507) (lf 936845485690978352) (lf 1040507) (lf 1040507))) (node (node (lf 11879587985) (lf 95665028186156) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 124803965157388) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901719) (lf 114355383959572) (lf 8120901719) (lf 8120901719)) (node (lf 3162395) (lf 1153035866567475262) (lf 3162395) (lf 3162395))) (node (node (lf 10738679948) (lf 6862999539014284247086) (lf 10738679948) (lf 10738679948)) (node (lf 34638576148527) (lf 1022431475628900388) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 1153024869035114522) (lf 57731273252903) (lf 57731273252903)) (lf 3440975)) (node (node (lf 30239724199971) (lf 7896134304032744914996) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 999889286625263628) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 140752387833888) (lf 7584211047) (lf 7584211047)) (lf 3506559))) (node (node (node (lf 10403029131) (lf 98966650683444) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1035930176393625658) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858316945) (lf 140752387686414) (lf 114912858316945) (lf 114912858316945)) (node (lf 141304358953183) (lf 8560136028093227171896) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 945853788618670227) (lf 119852807667756) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813353) (lf 1022408384407977998) (lf 31339772813353) (lf 31339772813353)) (node (lf 122060489179290) (lf 6789122477532624715798) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 122059750080592) (lf 3457325) (lf 3457325))) (node (node (lf 105014032031895) (lf 8412553062806469427246) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 1022420481854636088) (lf 4228325409) (lf 4228325409)) (node (lf 62129454243881) (lf 7010510433512864399392) (lf 62129454243881) (lf 62129454243881)) (lf 3408225)) (node (node (lf 3825541159) (lf 1026919678603984948) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 7674692288364302270476) (lf 14698520779) (lf 14698520779)) (node (lf 62129856913457) (lf 1044925280483508260) (lf 62129856913457) (lf 62129856913457)) (lf 119852807585797))))) (node (node (node (node (node (lf 155655) (lf 95666571755566) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 98964100481076) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1153030365653811212) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 8560081975002093977638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 117658348077110) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 1144016568390189114) (lf 3288719405) (lf 3288719405)) (node (lf 14027423888) (lf 82469546278932) (lf 14027423888) (lf 14027423888)) (node (lf 140204310257855) (lf 7969849224932702535736) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 139646432886828) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 124809469083662) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099727) (lf 8560009908611962896406) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522863) (lf 1153049061915164752) (lf 3522863) (lf 3522863))) (node (node (lf 105014031999119) (lf 7600977388355065577518) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825606689) (lf 122058139525176) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642313) (lf 7010555469509138186272) (lf 66528037642313) (lf 66528037642313)) (lf 3391845))) (node (node (node (lf 1597579) (lf 112159246647372) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 112158239719478) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 7674521152677973508110) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7231952435987167510576) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105863934074886) (lf 1026932875830526028) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318457376912) (lf 963883577471844430) (lf 97318457376912) (lf 97318457376912)) (node (lf 14497235140) (lf 140748226035732) (lf 14497235140) (lf 14497235140)) (node (lf 3211529) (lf 972878680756518968) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 112158239719468) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 1022425977131155478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241853473) (lf 999895884366217238) (lf 6241853473) (lf 6241853473)) (lf 3440955)) (node (node (lf 1335331) (lf 95665565597742) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 15235530844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 1153022670414479392) (lf 811083) (lf 811083)) (lf 3375473))) (node (node (node (lf 581639) (lf 126452897808486) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 126451354222646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551566) (lf 7010555459613533536270) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798647) (lf 8560145030894435418160) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 139648580960368) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1026940569861783642) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 936849882931986452) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 8560226102284798001212) (lf 3178773) (lf 3178773))) (node (node (lf 12550660251) (lf 1144034160575987756) (lf 12550660251) (lf 12550660251)) (node (lf 4094074925) (lf 1022421579755667488) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 1153035863883120662) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 88255274414891845003001860) (lf 8486340042399976734772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 6493929530858903093260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 7674737335355692335136) (lf 7584194661) (lf 7584194661)) (lf 3473785))) (node (node (node (lf 1253521) (lf 10604183596) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 8486466146488078221370) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 999903580410855438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17181802684) (lf 999917876343930928) (lf 17181802684) (lf 17181802684))) (node (node (lf 1812111379) (lf 927840484519739436) (lf 1812111379) (lf 1812111379)) (node (lf 103366241173668) (lf 1022408384273760268) (lf 103366241173668) (lf 103366241173668)) (node (lf 14564376728) (lf 127550328897556) (lf 14564376728) (lf 14564376728)) (node (lf 3195173) (lf 1044957172092174398) (lf 3195173) (lf 3195173))) (node (node (lf 88521357615255) (lf 837765192095285294) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911243935) (lf 1022431475763118118) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 1153049058291286042) (lf 128108608413863) (lf 128108608413863)) (lf 3473751)) (node (node (lf 88859811120685952419553286) (lf 927840487338524724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352521) (lf 7231916387398939181068) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 6936804524210208047140) (lf 7449927759) (lf 7449927759)) (lf 98966650126341)))) (node (node (node (node (lf 548875) (lf 1026919677798285317) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 927843783054671926) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 140746884349964) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 8560118003799113007142) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 10604183606) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 927853681478058060) (lf 7583703087) (lf 7583703087)) (node (lf 5839151123) (lf 855768595756695572) (lf 5839151123) (lf 5839151123)) (node (lf 1153061708313116862) (lf 1153025970560024632) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10256777044238889312262) (lf 981886979388424236) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716906541208) (lf 124805307432980) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245034143) (lf 7674584207470803320854) (lf 122610245034143) (lf 122610245034143)) (node (lf 3375413) (lf 140752388292696) (lf 3375413) (lf 3375413))) (node (node (lf 7010483411371519295630) (lf 8486430111093989425198) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969377509408) (lf 972881979761164350) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15638249700) (lf 792721501521838112) (lf 15638249700) (lf 15638249700)) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 113258624057422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1026938369496236086) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 6493974567954688507918) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131109) (lf 999900284157624368) (lf 8121131109) (lf 8121131109))) (node (node (lf 113810124955787) (lf 113260301844558) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959857203) (lf 1035941172046774350) (lf 3959857203) (lf 3959857203)) (node (lf 1769668) (lf 1044926379994693652) (lf 1769668) (lf 1769668)) (node (lf 3326217) (lf 122058139467832) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 1026933971449659436) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1044959918186889238) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520221224992) (lf 828744800982728726) (lf 193520221224992) (lf 193520221224992)) (lf 3244351)) (node (node (lf 12013838499) (lf 963869282075590708) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 140753059471464) (lf 13758931139) (lf 13758931139)) (node (lf 1958125) (lf 1153024869437767712) (lf 1958125) (lf 1958125)) (lf 3482023))) (node (node (node (lf 1630343) (lf 8053981191) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 7600977394952135344186) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8560081961807954444302) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781975) (lf 882802290162434096) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 837765192095219756) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 1144034160576168026) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 140749836845076) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293461) (lf 140750105575484) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 1144039658134208556) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 124805307924512) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1153049058022850582) (lf 130307766132933) (lf 130307766132933)) (lf 3375437)) (node (node (lf 810740302977712260) (lf 7600977391653600460852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 6051252709085342334988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693613) (lf 8560226086891635212320) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1138699) (lf 98966650142772) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 8486484160886587736122) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434573) (lf 936826793993306126) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089087) (lf 1044957171152650288) (lf 2089087) (lf 2089087))) (node (node (lf 5570224147) (lf 1035926877187244076) (lf 5570224147) (lf 5570224147)) (node (lf 31339772698647) (lf 1022425976460066828) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374874) (lf 5903651740395191353366) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3162407) (lf 140750642446404) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 95665028251694) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 936845486160740400) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 7010501426313609642016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 8486285992611741450374) (lf 963869284357554228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 8560081960708442816524) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 8560118002699601379364) (lf 7449731119) (lf 7449731119)) (lf 126454441500774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107179572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1035930175722176566) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 78071499751438) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 7674701309857208188966) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 981886983952089146) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 981896876469731404) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794259) (lf 828750296124751892) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 7969885253729721565240) (lf 3260675) (lf 3260675))) (node (node (lf 963853893275631750) (lf 102262634922028) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 124806918242324) (lf 12416516248) (lf 12416516248)) (node (lf 140202699579551) (lf 7674593214670058078230) (lf 140202699579551) (lf 140202699579551)) (lf 3522869)) (node (node (lf 8191210140627843072142) (lf 8412697177994545545262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5570601027) (lf 124809469542470) (lf 5570601027) (lf 5570601027)) (node (lf 15638233256) (lf 6936804522011184791584) (lf 15638233256) (lf 15638233256)) (lf 3539303))) (node (node (node (lf 565253) (lf 117656804851798) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1026940568519524406) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 7969714093854136991758) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523817079) (lf 846773493143404592) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842263877932630150) (lf 119857371611226) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840803) (lf 981902374027870294) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788998) (lf 891809487940616212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260685) (lf 140752388030520) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 1026938369496236076) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844221082) (lf 124804905271322) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 843875) (lf 1153024868766679062) (lf 843875) (lf 843875)) (lf 3440961)) (node (node (lf 1351717) (lf 98963563135028) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1152999579327774732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958115) (lf 7969849211738563002400) (lf 1958115) (lf 1958115)) (lf 3391859))) (node (node (node (lf 598033) (lf 102265185058860) (lf 598033) (lf 598033)) (node (lf 34637770743823) (lf 918836586618650682) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439695047) (lf 999900281875922958) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872496543863466033208) (lf 8560181059691454447664) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805715085) (lf 981880382318559276) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1144039658134372452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 936853181466918932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 7969930293024530235454) (lf 3227927) (lf 3227927))) (node (node (lf 12684894363) (lf 139646433361964) (lf 12684894363) (lf 12684894363)) (node (lf 4228309039) (lf 1022413883442593828) (lf 4228309039) (lf 4228309039)) (node (lf 1044961022799544484) (lf 1153018271965249562) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490125)) (node (node (lf 1026919682362613892) (lf 918833287546896436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 7674566187574735667212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 122056528855072) (lf 15906676941) (lf 15906676941)) (lf 3408255))) (node (node (node (lf 1812062219) (lf 963869286907691060) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 1026922977138868282) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 972855591012335630) (lf 7583965257) (lf 7583965257)) (node (lf 1720444884832075838) (lf 7674692312553558081592) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14161207443) (lf 102258474139692) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 124804099375118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066907) (lf 1153006177068728342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 1153049061244076102) (lf 3375405) (lf 3375405))) (node (node (lf 122606352326799) (lf 7600896323561772761134) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228358193) (lf 1044931878828441648) (lf 4228358193) (lf 4228358193)) (node (lf 57731273498697) (lf 8560027928508030550048) (lf 57731273498697) (lf 57731273498697)) (lf 3342685)) (node (node (lf 1384489) (lf 981883682867068980) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 999900281741705228) (lf 5302214667) (lf 5302214667)) (node (lf 17114718415) (lf 999913477492047908) (lf 17114718415) (lf 17114718415)) (lf 98959536521221)))) (node (node (node (node (lf 1335431) (lf 1035930175722176517) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 963882476215304246) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 6124994650483552600078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 999913477626265638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 102265185566778) (lf 1171471) (lf 1171471)) (node (lf 97318457376912) (lf 1026932873280389196) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 891800691847462932) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 936849883737489464) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 981896874993221676) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 15234465812) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 7231916392896497319958) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3522871)) (node (node (lf 270353) (lf 1026916380069101614) (lf 270353) (lf 270353)) (node (lf 14161600707) (lf 122059750137936) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 7969822190140798730272) (lf 892971) (lf 892971)) (lf 3457387))) (node (node (node (lf 1105927) (lf 125351842578439) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1035953265466703926) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 1153011674090078222) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523800679) (lf 7305766433879904206896) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1144039660281905252) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 1035945569556414550) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 122057602236436) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211535) (lf 1153025970828460092) (lf 3211535) (lf 3211535))) (node (node (lf 1270046982567772170) (lf 1144031961552699436) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548349) (lf 1022413883174158368) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 7674728322658879438870) (lf 1892579) (lf 1892579)) (lf 3195205)) (node (node (lf 55528894308389) (lf 7600896326860307644468) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834057990211) (lf 936825693675880460) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859755) (lf 1153025968949411872) (lf 1859755) (lf 1859755)) (lf 3375481))) (node (node (node (lf 1187975) (lf 119857371365420) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 927843785336537146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 999902480899211278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007707) (lf 999913478297354288) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 95665565057068) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 1022399588180606988) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882121) (lf 122059749982228) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 972881979291402302) (lf 3195163) (lf 3195163))) (node (node (lf 12617777306) (lf 8043591159733843034158) (lf 12617777306) (lf 12617777306)) (node (lf 69823216705591) (lf 124805576359972) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 8560145018799807512602) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 56628540203047) (lf 8043708256622689763380) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1153011673955860492) (lf 7047028807) (lf 7047028807)) (node (lf 8523751535) (lf 1153049058693939232) (lf 8523751535) (lf 8523751535)) (lf 3539327))) (node (node (node (lf 11476770955) (lf 1144013272002838580) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1035930176930496570) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027440332) (lf 720658405899026452) (lf 14027440332) (lf 14027440332)) (node (lf 141304358953151) (lf 1153024871048380472) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1243006692703223812) (lf 125351036895276) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136309) (lf 1022418280012775438) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410617757850) (lf 7010483406417541988374) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359023) (lf 1044949469739319376) (lf 3359023) (lf 3359023))) (node (node (lf 122606218076311) (lf 8486340039101441851438) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228259873) (lf 936849884207251512) (lf 4228259873) (lf 4228259873)) (node (lf 66528037642341) (lf 7674593220167616217120) (lf 66528037642341) (lf 66528037642341)) (lf 3440993)) (node (node (lf 7046766631) (lf 1026919679140855860) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8560136003903971360780) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 140752387866660) (lf 62129454063665) (lf 62129454063665)) (lf 119852807585799))))) (node (node (node (node (node (lf 548871) (lf 1035923580867362862) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 1144013269855240244) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 8560226075896518934540) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488242360368) (lf 1153018272770555942) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11476885643) (lf 119857371365430) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 7896134317226884448332) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1044917583901540372) (lf 1728595) (lf 1728595)) (node (lf 1153061708850118878) (lf 855785090444673080) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10256632912558071889926) (lf 918836583665713196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120639529) (lf 1044959917650018318) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 1153009475603660822) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260721) (lf 122060286951512) (lf 3260721) (lf 3260721))) (node (node (lf 122606218043535) (lf 918829989012013102) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969646010416) (lf 1044959920468590648) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66528037642281) (lf 7231916398394055458848) (lf 66528037642281) (lf 66528037642281)) (lf 3424613))) (node (node (node (lf 1335443) (lf 112159246712908) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 1144026463994478646) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 8559964868217642598414) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7674674293757002055728) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105863866925062) (lf 112160790151244) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879645328) (lf 963883578008715342) (lf 11879645328) (lf 11879645328)) (node (lf 1769682) (lf 792723697592205332) (lf 1769682) (lf 1769682)) (node (lf 3227913) (lf 999917876880801848) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 1144026463994478636) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 1022431474689376278) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241787937) (lf 1153018271696814102) (lf 6241787937) (lf 6241787937)) (lf 3473723)) (node (node (lf 2617548835) (lf 837768490630168628) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 127558583386204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 7010609512704666730528) (lf 811051) (lf 811051)) (lf 3408241))) (node (node (node (lf 1171591) (lf 126452897874022) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 126451891093558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 7674638246268285353998) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 1153025970023153712) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 139648580960376) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 9371972930014716657754) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 101161244229652) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 1153035866433257532) (lf 3195157) (lf 3195157))) (node (node (lf 14698143899) (lf 1035953265466703916) (lf 14698143899) (lf 14698143899)) (node (lf 12685107381) (lf 1022425977802244128) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 122055857766422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 88255274414894044227608580) (lf 837768494254080052) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393151171) (lf 6789077436038792790028) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194637) (lf 8560181050895361425440) (lf 7584194637) (lf 7584194637)) (lf 3506553))) (node (node (node (lf 1384593) (lf 139648580960300) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 963872582355566650) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 8560145012202737745934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2097340) (lf 1153040263674527792) (lf 2097340) (lf 2097340))) (node (node (lf 5570207763) (lf 963869282075574316) (lf 5570207763) (lf 5570207763)) (node (lf 103366442524836) (lf 1022413881831981068) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794139) (lf 127558247841812) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 140752388079678) (lf 3227941) (lf 3227941))) (node (node (lf 88521357615247) (lf 918829986595913774) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866543) (lf 124805710577702) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 6493992592248802672672) (lf 135805189808295) (lf 135805189808295)) (lf 3490135)) (node (node (lf 127005338443943) (lf 8043744285419708792884) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 7674638245168773726220) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 7010591500505180471332) (lf 7449927727) (lf 7449927727)) (lf 98966650126343)))) (node (node (node (node (lf 286739) (lf 1035926879402246196) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 963872580610506806) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 140752387670028) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 999902482509824038) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 139648580960310) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 963882477960216652) (lf 3288703017) (lf 3288703017)) (node (lf 6107586627) (lf 1044919782924828692) (lf 6107586627) (lf 6107586627)) (node (lf 1148553160883421374) (lf 7674728341350577111096) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 118208171532435) (lf 1026922976333217836) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416614568) (lf 124805575901204) (lf 12416614568) (lf 12416614568)) (node (lf 140202699612319) (lf 738672808435154966) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 17181687900) (lf 3391797) (lf 3391797))) (node (node (lf 8191075032088930599054) (lf 927837188266770478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441184869865881632) (lf 1044959920871243838) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108541542568) (lf 999895885037305888) (lf 128108541542568) (lf 128108541542568)) (lf 3424615))) (node (node (node (lf 106501) (lf 113258758275150) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 1035945568885194806) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 6789122473134578204686) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131061) (lf 8560118009296671146032) (lf 8121131061) (lf 8121131061))) (node (node (lf 113811198828687) (lf 1144027565653999694) (lf 113811198828687) (lf 113811198828687)) (node (lf 3557187619) (lf 9371981930616901648462) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 828759092217905172) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 1044936275599786040) (lf 3178765) (lf 3178765))) (node (node (lf 10805780631) (lf 113257214492716) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 1022405086678351898) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520221159456) (lf 8560117995003019984918) (lf 193520221159456) (lf 193520221159456)) (lf 3350935)) (node (node (lf 11476983971) (lf 981883680853508148) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 5903597691702104670220) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 7231979448788838760480) (lf 1941731) (lf 1941731)) (lf 3506545))) (node (node (node (lf 335879) (lf 9060679792) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 7896125300132025040954) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1153018271159943182) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500640313) (lf 8560172052492199690288) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715087) (lf 918829986595848236) (lf 10805715087) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 1035953266674679908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 936852081955274772) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326229) (lf 140752388063292) (lf 3326229) (lf 3326229))) (node (node (lf 120409073901723) (lf 126451354222636) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 124809469231136) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 8560036932408750424090) (lf 128108474179749) (lf 128108474179749)) (lf 3391821)) (node (node (lf 1026913085091496068) (lf 7896125296833490157620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 6493974566855176880140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 1153035864554209312) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 1006739467) (lf 837768497341087796) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 981886980865081402) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 999913476015652878) (lf 7583965263) (lf 7583965263)) (node (lf 1720444884832141422) (lf 140752387964976) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5570256915) (lf 98963563118636) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 1022431474018287628) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191309338) (lf 6493947550754970746902) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211559) (lf 999913479773749318) (lf 3211559) (lf 3211559))) (node (node (lf 105014166282391) (lf 95665565122606) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796044462) (lf 1022431476434206768) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 7674584212968361459744) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 1035920284480454790) (lf 9371909858729212428340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1153018271025725452) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 7674692301558441803812) (lf 17114718439) (lf 17114718439)) (lf 10604306544)))) (node (node (node (node (lf 1138821) (lf 1144013269854748679) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 102262098051126) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 140747017977870) (lf 51132727140365) (lf 51132727140365)) (node (lf 974899) (lf 855775194840023078) (lf 974899) (lf 974899))) (node (node (lf 13758472331) (lf 1026922980225876026) (lf 13758472331) (lf 13758472331)) (node (lf 7583703081) (lf 9371927886321861476428) (lf 7583703081) (lf 7583703081)) (node (lf 1728707) (lf 846764694902669332) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 999907981276004408) (lf 3416479) (lf 3416479))) (node (node (lf 963857191877664902) (lf 1144016568389681196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 124807186710548) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699514015) (lf 747680007689912342) (lf 140202699514015) (lf 140202699514015)) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 981880383795314734) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13356277955) (lf 972891875365814352) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 7010591498306157215776) (lf 909421) (lf 909421)) (lf 3178857))) (node (node (node (lf 1155205) (lf 119855828041818) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1035947767908483126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 720654011879129102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 999902483180912688) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1035953269224816740) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 1026938370301657174) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 936845484885409812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293453) (lf 1153049060304551992) (lf 3293453) (lf 3293453))) (node (node (lf 14563942553) (lf 1035945568885194796) (lf 14563942553) (lf 14563942553)) (node (lf 855787295844155546) (lf 1044959918455324698) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 811075) (lf 7674701301061115166742) (lf 811075) (lf 811075)) (lf 3473729)) (node (node (lf 29139809902627) (lf 98964100005940) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630279) (lf 720652908340871180) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 855771896305139744) (lf 1958091) (lf 1958091)) (lf 3424627))) (node (node (node (lf 598041) (lf 112160789856300) (lf 598041) (lf 598041)) (node (lf 34637770711055) (lf 7896134307331279798330) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 8560117990604973473806) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543862660726840) (lf 1153030368069730352) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11879456909) (lf 1026916379263352876) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 139646433427568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 1044939574134423572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 936853182272372798) (lf 3277079) (lf 3277079))) (node (node (lf 12684845197) (lf 139646433427500) (lf 12684845197) (lf 12684845197)) (node (lf 8523341879) (lf 1022418281489170468) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 8560117997202043240474) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359055)) (node (node (lf 1368103) (lf 918833288083767348) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8560009903114404757516) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 1044923081460252704) (lf 1941709) (lf 1941709)) (lf 3441023))) (node (node (node (lf 2885902347) (lf 1026919681690992692) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 1026922977675739194) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 1153040261392826382) (lf 7583965201) (lf 7583965201)) (node (lf 14093884496544902529086) (lf 846777891189915704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013756563) (lf 112155286749228) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1022399588314824718) (lf 1515577) (lf 1515577)) (node (lf 122060489244874) (lf 6125039690877872898070) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 999917878491414608) (lf 3391789) (lf 3391789))) (node (node (lf 122608365609119) (lf 7896044228741662457902) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228358177) (lf 140749300326448) (lf 4228358177) (lf 4228358177)) (node (lf 66528037642343) (lf 6494001599448057430048) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 2751782949) (lf 9371927873127721943092) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 8560117989505461846028) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 8560226089090658467876) (lf 17114718383) (lf 17114718383)) (lf 112159246352428)))) (node (node (node (node (lf 1597575) (lf 1035930175722176519) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 1026932871938015286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827885064449117683724) (lf 6493929531958414721038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023651) (lf 140752387883046) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 1144016570537721914) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879694504) (lf 1035940072535146572) (lf 11879694504) (lf 11879694504)) (node (lf 14698569923) (lf 936836688792256532) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 999913478834225208) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 1026932871938015276) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 15235530772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144036915530023070) (lf 7674638250666331865110) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309881)) (node (node (lf 10805829785) (lf 1026916380605972526) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 124809469624400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 828750298540867616) (lf 909411) (lf 909411)) (lf 3506539))) (node (node (node (lf 122887) (lf 125353386180708) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 125351842578486) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806791) (lf 7305658328797149446158) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523800663) (lf 7674701315354766327856) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 126454441312358) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 117655798153302) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1044931877552914452) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 1153029269363392572) (lf 3244303) (lf 3244303))) (node (node (lf 1270064574753816586) (lf 1026940568519524396) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094124085) (lf 828750299010629664) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 936831192039817238) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 55528894341157) (lf 7896044232040197341236) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 122055186087948) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7305793446681575456800) (lf 1663147) (lf 1663147)) (lf 3408249))) (node (node (node (lf 1253511) (lf 125354929586220) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 927843785873408058) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 8560136005003482988558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007675) (lf 8560226095687728234544) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 98959670804524) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571364) (lf 1022401787203895308) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120901705) (lf 1044949469739221012) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 999917877283455038) (lf 3244315) (lf 3244315))) (node (node (lf 103364831690892) (lf 8412526041208705155118) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216705583) (lf 1044959919126413348) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 999913476820959258) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)) (node (node (lf 88858040197222780681601030) (lf 8412643138097551884340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 8560036924712169029644) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 6789194542823244169252) (lf 7584211023) (lf 7584211023)) (lf 10603560965))) (node (node (node (lf 13624254603) (lf 102265185058870) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 9371981919621785370682) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791199888) (lf 792716001010696212) (lf 114912791199888) (lf 114912791199888)) (node (lf 141304358887647) (lf 7231979461982978293816) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10182836929063844724740) (lf 126450682740780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655849) (lf 1022425976594284558) (lf 3825655849) (lf 3825655849)) (node (lf 999919527894007962) (lf 7305631311597431685142) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408175) (lf 140751447752784) (lf 3408175) (lf 3408175))) (node (node (lf 105014032031887) (lf 837765195719196718) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 1022431476971077688) (lf 4094107697) (lf 4094107697)) (node (lf 62129454227529) (lf 8560036935707285307424) (lf 62129454227529) (lf 62129454227529)) (lf 3490145)) (node (node (lf 3288670245) (lf 9371972909123995729972) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1153024868095590412) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992464) (lf 6789194543922755797030) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 125353386082348))))))
set_option maxRecDepth 524288 in
private def p25259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275c478834108e60a4c7618e351ff3037c2424ff78a023fd62eb89d683cf16cc0f34ff38a2e21ea0f3cfe71412079c1a48f270d060cdc0a2887a8eaf1f4c3ab45618a6a15827f8c0d101653fbe1df855c9fdb0eb40164feb9e2a3fa610c83169f6b0fdc218479b8ed61e6c7da4fe78cda3f961a48f2c8db71f2c36d4f8d9f1a016a78cc5bf046608d478c4fe38a023b9c4eb4fe1842e164a3acc79b0f9e1d6238fc7770e3d3f7e24484b68d431a8437a4fdd8c460cca7edc5dd0cdd3f663ce85aa9faf192c3434f598c520afc1608f5909fd3f5623686049fa708bc2e04fd1815e118a7e7c3b308613f3631484a69f9708bc1b385f70666188c3474fc78fa61da233ac65b0ce93c9e1a4866683cf079c43d4ee786923cfa70cc5e90ce9352e28089d68eff1904339469d8d3a1dfa5d5c5dd0653190433741e783ce0d24151c5b10cd5079e194814503ce3f1c70c8a09054627d46a5834d06ca26dc4b18641175617042eb89d70a023c9c4784d4b9c32352c50441e79c3228247e381e71a9726dc1ab8ee683cf079c1b289b7061e258c75a8e1f05da352c0c28c7b04a23f2614f8e6e9f8f1a4470cc3690676188c7e189b703ce17dc2f789631c32280a194cfc7141216cc335822f12c623c4194828506b20a7c7214fc7845e258c11985b9102a0da47e18649136e280c0f98e1983ba0d5470c4fc5892e12640164fc386d21a3a151c14f09f50a7e1518067053d3f0604e84629f7f17ac32d864106c219c27dec40307fe00b27ddc53d0be20f2c326856c9f73084410585529f6f14f42a081ec9e4b3c943374fb589d618642d54fb38d421e642d54fb18b5609643cd87cf0dfd1dc634e87709f531f3c3b54f59880a00b21fec6911eb10fe61fe83f900591f463e88f909f4f0a4c3004fa58a7e15040164f958936142427f4f919f4619ba5bac63f0cdd1d4e3d687528e0b3c6c3d247038fa61e92380c65b0ce11a7e14986048d3717542e046998a76174c2a94697836207ca301c0af045e0d9413e443d845e09f212dc69f0e09079e47881e704b63e8c504425b83ce17dc2f78a0512c6280c143864313da3e441058a050bde280c7d48211041a21ec28a8e6c83cf3e4410582111f4a27f42e68533041a17640eb81e7141217d42fb85ef13ca28144b18a0304460a1c7d48b750abe1e2c3c6878f0d421a5c34c87a50f361c0430185ab087a096a33bc357136d079e4db83570cb63e4410582111f4a27f429985d903ae19dc3eb87d90d321a6c3c787031f2a258c0f38fa714053e567ca8a049f5f0dfc1784fad8f861e3a7cac5d903ae3e527d0c22704b13e76111828704b13e460eb8f9103523e844b181e90bee3e745044fa98ade15c47d289fc9f3b2814501863d0a6a176433787d70d321e3c2af85711f3a27f2188c3110b5515861df85609f4309347d08a09102a17bc0f84fa38c8226da7d0ca051f4227d432e85d903ae26dc1b086410cee1f6434d87031f2b3e5411188f09f433e440d881d71f42280c2f985f10bde258c5028a09136e3e8c2ec89e51412190432d86770fb21a6c381875d0fa21a843d2846f1f523e527d5c2b306393ea62ce85a90c0a093c2224fa19f4219144db4f9d8b6a16b47ce4fa18a6a3e440d881a90bb2075c7d08fa78abe15bc7d289fd0ae228127d2c5b50b5a154a7d1c5b91f453e863c786990fae3e827d1c34d06be21ec4e4814f06753e862ec85b70b6a16b424a862b09ee198c33d8f9f941219be32d866e9f3b164c2a94f9b88d217fa7c8c8151f211d3627584210ed21f4c3a64f9982720c5a3cbc7450f2d3e5e1138f95851a09627c9c7ad0e053e460f585f303dd3e3e02581eb0be63d727c6c7a30d513e2e1cb83ce9f1300ec03f842701353e1e01c820b035207427c2c49b09f13e0e15c83329f03188c31484d2897b12f4262862a9eff3dfc6c082091b213dfe10282071b453df60d481ce9ef701341cd83f707993de66d883dd1b75115622a8dc307be37326dfcdbf07b20f5c6e04dbf9b8a0f7c6df4f778baa163a7bacb4707b22d227b9cf731b8e0f5c6e14f7387ba0f8c6df445587ce0f8c6e043d587aa0f4c1e8844b072e10c21eac45507a93dc62f883f70b813da60258f689edf081c1018d669edb012c107806a9ed70db42fb8370992f055c64b4f6983de00ac1e84f678896120a7b2c04d00d53d8e6ee85fd1b9d3d8629e86490c551b963e686e49ebb082c7ae4f5f826a068a7aec04b035207ba7adc0d501ba2fc23a2c7cb0e893d662e986649eaf1edc3e187248eab1d542d5869d0f3d3d562fc84669ea71f4c3904f518fa61de27a7c6970fa9128625084fe9e6314cc31885cd1e61154629d85509e9b0cdc7a5c5b30cd53d2636a87bb0d7d3d1e24a8f4587f613f27a1c1471e83100427d4f3f8bae19aa79ec7dd07161ce634f87389e77126c282840109ed3ce624d8505080213fa79bc53b0766155a79ac7d50e471f3c3914f33855a0c72798c1bf0a953cbe235852a9e5b1a443334f2b89b206642984f298bae1a443314f278cb619cc3ea86970ed60fbc2e78f270c3213aa793c65b0bd6088c3388f258b561f54188c7cf0f350c3e1888069061d3c8e15f81ee9e43136c31c8f1f8c5e0c1432a4f1d8e623c6e3e987d0867313f431483389e3313f4250c49f094200b21eac39b07a93c5e1f683bf08853c560328069054d) (q (ReplayFast.packedGroup 6 0x7820f1c04303c5077e02181de820700c408143ab806a0eaa0e3c033038d079602181e4820300c408040fd806203f21e1c04507850f1602283c4878301141e046738cb619ca2afc5350abd1bde3e786f68e9f1f3c3a747818f9e1e12355c7d30d551d863e9878a8e931f4c3b047178fa61c5a2e8c7a30ba100563d180148e831e8c3a046e98f461ba235ac7a30d691c1e3d187068d831e8c360473f8f461d2239dc7bb0e7d1bc63dd86f08dab1eec36a46c98f761b2238ec73b0e391c5639d87148ecf1e043b347878f5a3f623bbc7ad0f551dd63e187c08e231f0c388474b8f861e1a397c72f0ee91d0e39787428e7b1cbc3a547098eee1c22379c7770de51bae3bb86ea8ddb1f3439e46dd8f9a1b72349c7cb0d251ab63e586ec8c3b1ee430e46ab8f6618722e8c7a10ba116ae3cf85aa80b71ab402d46a58d56016a351c6a500b51a56351805a802b1a5400a476b8faa1f3c3b584f29c33196c70c431d8cbe0c72192c65f06490c7e32f831e8647197c19144ef8cba13ba279c65d09e513ae32e84ea89db197427644f18cba13c22a4c5330a91152e299854aa05301348144ffd80923ff27f8c0471fe11a5e02586969f1f082c7c74fb98a763ee27c5c04d1f15180e2fc860296eb17a45ba4f7d84163df27dbc21d0b2507ae02581ea83df012c0f741f3809607ca1e8c04d07a10f3e02683ce879b01341e643d3809a0f4a0f8c04b03e1073e01c81ce9e47012c791439f8a7e0e7a05ac047016915b629e856c8227012408941158092045208bc049022d02c602380b08167011c059409b806e026a088c0490221154e29d85528aab14ec2aa456b8a7a15aa2b4c53d0ad1073601c81cc83ab00e40ea41d1807207420e9c03903a50ed601d83b48aaf14ec2ab4ed380723b4a5eec04b1f6d08ee11f823b17b940d626d86508d271a4c00a5033818e032c6cd4ddd870a3772042c0850b8140c61e8853f073a18aa817c62b01f6022e2de85bb01163e92816cdad1cfa0e1471c502b82c6057403d809aa053111c1cd83cea04f17340df8244a04b0fb42358444a0473ad41c28dda9feb00942018ff48953124c2545021880602b40454da187ee118a6b9cd7319420b2c6d0501f993e304c2208c9c9da7018400e81d098cb319476c84411da51c8629a85e70c8a07742af46a18d421c8280ec7130df71eb437d501b844e3fea799c2271e651d763d6875ca0330ab41685017858618aa80ac791201d404e16887898f121eb43895011844a0d047fd46f98f0e1f0c37c500f85560be41784f579eae187237ec7d30df940360fb8b68a00b401402d500b80b6401404a50099ea61cc23c7c78f0f861d6a803c7ad0f11178e2f1855c8d4f1eec353805a8ebf1d7c02d41ed84c607b2368c7cb0da13e4609a8f908f6b1f3c3da861c8d531aa402d46c78f9a1b1a802c6b10d49400638487770d853ffe07181089ffb04cc0884ff587a2119a7f9c2f30fae1c663e187189fbb18c43dbc7c30f6e1872387c7cf0e1d1aee3e586ba8d631f343584f9f826e3e4606d806a9f0f037403546e580b6070c37286a48d531aa407e87a30d951d7e35387bb0ebd3d4601f802f00de02e404f81c50d7e1b9e3dd86e69e9f034c0354f1d9e3a0e1a792c13900d51f460ff81c08f3b0374241479b85820afc1fc472b8e561cec3b947698c9217bc34445a18cbe0d743bf452f8a5e3d443b441e783ce168479389c88f33036c0d147639fba1a223acc7c30ec516862e185d7140a275c478879b13ea1d642d083ed13ca3c942858a0908e61f443e987a50d3d1d6650285d313fa175c4eb8f4f13ca11b42ef85c30a6623c4112865f0b561e643e987a50bfe15c4501856f0f3a1eb43ec85af0b5a1d641db85690c6619247cf4f4f8f3627d447882250ba627f42998a050cbe170c792850b1ff93c963cd90009027125427b479b91e208942eb89d7140a197c2e183ef1fea204c4f68f2513ca144450485dd0a023e447a7879a9e4b204c4f685d713ae0fbc47882250ba627f42998a050cbe170c2d785ad0bbe11b43ac85ab076e1e643e987a50bfe15bc2b88a030c9a15a2409c5d713ae0fbc47882250ba627f42998a050cbe170c7928a0910263e1c4f285df08da1c0e2d585ff0e061e627c3c5c30cbe28142e989fd0a6623c411285d713ae0fbc7928a091fe63fd2409cff50bae275c1f788f1044a174c4fe8533140a197c0f385c30b5e16b4409856f0ae2280c324856b0ad23e1c1db875913ca112c1e483b508e63bac2a28df88eb3177c23685ab0eb2110a7fac5d713ae0fbc47882250ba627f42998a050cbe079c2e185ad1fea27b47eb8ffd941217742d5879d0f5a1f647c84ff58bae275c1f788f1044a174c4fe8533140a197c0f385c30b5a3c9450486871fea19243938a030f5a176c7ec4f258bba18fc7924ff591e2089432f81e70b5a1a341a689b705660d0418e4fab81be01aa7d1c73b0e551e4638d86778f5a1e42338c65f06ba3eaa0f3ca051fea19c42e989fd0a661f643d6879d03ce28242ee8ffd13ea3f9c4e4865b0b860fbc7ff85aa8ce3079c50486770bba196c7d18670a007196c338861706393ff624a85b109fa051c43d41e783ce27d47fe887aa00327d424a85b109ed3ff62878ffc9fff08944784ffd8b62051c27d4ffb8cbe0d3c7d54ff7891213aa0f3cff703ce27242eb8661140a) (ReplayFast.packedGroup 6 0x15c02a805903821bac36686b701fe002404743138ac60f9411e90fb21fe0e8c1898db107ae36bc86d8049008e33f461880e300de0f821d1c05700aa002c00783da86270f942b190fb009a08f487f90db1b5e015c1d186cb06250e8e02a80590d6a1ba404a83a3038543fe02b8059042208746bd8d97034e0b2c08191070381158e11e805700aa01646dd8f7907c636bc1cb8c990ac61acc04780950012002c20580fd076a1b2c2a186e90385158e0498db5193243ec02b86c901fa03840718cfd0853132c08a43e5847a0f94004806f1862034c6d9805700aa32646db80fd082e1b2c35a809487cb019c11e90fb00ae015464c808f0d661b24189c103058a0b2c1898d9687c3015c02a8c9907b7023c086d0b101f9024e1f283db1b6636c404980d31862043487f9108821b0f946d9809301b22f4c0698c3101be361403383e11b5e0f6c6d8839707d236ec5a2840b084610a423d83cf0ab2158c2b285c11af6043488b81a5034e35b42a781ce821b08f46b6854f0356073a049d11519fa0f846d783db1b620e5c02683e51b660fa46dd90fb00ae016486d8211042e087410d8d7b1ada365c6c281a705da1204205842b17a608f40498c31089e0f341e784af0ab2078c37986d90219024e02a805904a201bc04981de890343fc240510987d236ec1f08daf07b636c41cb83b50a9e35b42a183e51b6601641e784810ab2159406c80df1af62f4c6c281a704a2442288cc0e501f9442611e81e12212070a88bc05500b2094403781e10127024c377c6b10ddd44561ed8db107ca36cc1f08daf072e36e4889c44b099e0f3287dd0fb1b6a0f6c6d883e51b66019487f8482a2233264165910aa21f1eb4886c6d30d8e03f2885c05700b207148838102a2131ab437150fb89c643ec6d983df1b5e0f646d887cd07ce36ec2b28d7b026633f464c80e30272365c034805700b216542a1854f1ada0b2c0d380ff038a441e37586cca20b01bc87851018d621af287dd0fb220243fc7bc51039932015c02a840b08562f4c03780fd21620242880d0fb00ca01a42428595076636bc1eb8db121ff112c6dc50fb89c6019487d84831b6543f607f90b9a172042287dc3d907be36c48318daea1f301bc05150f1814243c435e50f781d204fc08486d50dbd43d621d83d907ca36c46da8397079a43ce2618db8a1e31ac404850ef80e2023c09f86db0d5d43b603c80cd0165400e78d8f53200543ae39987310e463c6c80150e98cbe439c3c387270fb2400a873c6130c3643963808f350639438e17082e521c308540e750df85560be416850dd823a432c07486bf0daa042286dc03b00d5436603c809aa1af0dbc0578370a1ab1dd432950d38c72136c25a50d18d561ef2867c0e9020d433605e80bb1b11432e03a80a0a193032405f8c2c995300c401a80331951431e37586a4a18b019c0328316a187363473185291cb543063ba87d6a17f04bc08b50bd819e316a85dc0ff21731b1c36950b78be2170285ac46b151d42ce1018f8ca1631ad4365431f855a0cfc18f50af8c6a19ca089c0f1022542b615582f2a15729742358a52a15317c432683cb0ad11d8e0df86310a9119963b18664a14f06fc16850a58bee0d9c3474f83868e3e0a851c9d508d6278a84ec347213942861808654a13f191c31d8abe8f2319140ee87210f220bc223cc3e708f1427615c83348f9f17b43e7509b8ade15aa84cc7750ca9425e159831ea12b04cc08b5093841e07c23b1c5ad0b661d8a848c493094d423e09a8314a11b0eb4252508b80ca1212844c2b905c1421e325868ea10b0d041128320a10717e42e050818eea1c9283fc13709c941f6235841c8ebf0ae431544798ebe11e283dc30505a541e61fd8812a0ef14047875075902616c433150738c9217bc34350719e6a19ca296c4db0a5941be8038546a0db15bc1db8568a0d713643285069892a1292833c5f30ad141960d681cca0c70e5c1e65061876612aa7f6c2bb1fda12aa82fc5ef0c9215b42b482110b2941761d084a8874f1d1c37683a6a0b708440f55059874a1d0c02d50578c5a151a82ac7bb20a719443b0c7610f7941462e98550a09f0204058504d843a163a825c62d0ae6194a824c7750ed9411e13e827f045a07ba822c22f0665410e156831ea0830ecc252503f86920db27e7c5d51f9d40f604080b2a07714041f787a2a07317dc7eb4ff58a023fd278bc5d51e2d1ee623587b8a06f1d743b7500b8bea3f5a7ffc4c309c93fde2eb86629feb0fbc2754fef8bae10d27ecc5d30cc53e7610981d49f230fcc2754f3381e2044278bc3b30aa1325e10d85928fa717d434347d18eb61d6425a47cf84461e1a22fc5b708bd1f361cb83d08f9700bc805474d8cba1d323e1c21506251f0600c8ff48f77190c7f743d5809a0f523dcc5e51e2d1ece32f8f328f5b01047ff45e38a6a178a0f6c04b03d91eae10c8f908f4719747fb47a180661f423cfc5e11f391dfe32d877e8f17054c64b478581ae0a9a190c65f0641151e29985468abb14d42ae41c38066070a0e2c0330389070601981c0874f00d41d343a5806a0e921d4c0350751024e0178092811f00bc0474091805e024204ac02f0129042e020810a82130104084410d80820432083c041020d03fe01880fe813f00fc04f40a3807e028a050c03f0141029e01f80a6814b00fc05241e18086))) (q (ReplayFast.packedGroup 6 0x2a7a5a9cb53201a2d7a8c3c07901614616060918380e2023a8c0c0cb017a2c025acc17505012c5e5ac8b17058e2c3a5acc2c905962d625a9c20303fa2d4a5b9c6a30d8e040a5b4c07901692d865b08b7303f22da25b0c20703fa2d82382c5c50e0945fe4fd8573140145f67a9870ca2f704740845179808a010459240ab8156118a8bbc6830d2145d629d8541042e07428b9c53d0a7e130c1e850158e460c72390c64506aa1c840ee90148e872d7c59082cb170d0eae02d8743075545c65a08b3905962c328b7c0df0905434e2ee86350e01133e02084cf185131ee2d685b304f92c260d882c28acf0b2c60b4429826610a2267c04518d2159c2678c7a8acf434c0218c41008a31a45848566a1a704bc0998c3921a631da2b3c11500523c4c2b383d0a2271004231420f841e07ba869c04518d214a46398c7b2226133c014811500ca3d9a199c1a903990afe24490d284670afc1198332a2db15b482d85689eb3155c10b8550930b11cc23789848a8f18b42a344a181aa10d211ac14f0942053c11a833a894318a47ac42358b7e08cc11a84a0a1330d5c3bf830121321f5a86dd0db0f7945ae249862a8f7714d43dd51698bea145c7e151678aba19441db84d909a5459601381eaa2c7141c34751619b12457e6d983791b3541562ef85350aee41528aec131022d3d6627f84071eb1456e1e5864d09a545662be86509ee314f47b851579f461f7438051558ae2176c7d35153a24e19428a8c6510ec215728a7c7010b460c728a6c65322971dd43d451498526091280cc30520313e9e2e48fa6a28f0c1415687b50f7e194a8a2c21703a9450e15586aaa28317741a990e8a27f0c041a79011227b40241c3513b8bba171c23985fea273089418e5137835207aa382c5dd0c6a15f43828700a26b0fec20283b4a23b44743ec51338f021e9a86ad0d50fad44c62be8549225f449c329512d876612b4895c4ab2253124c27245478afa151a893c7810f7d41be83787c4a24b04dc891c0dd0345448615e82e0a23f1254253511d8eee180286dcf1b0cdd3d1624d8f448e0b1c142ff50c782de3ff285bc25703bd408e16581c09f930f441e68f7b216d3da608a8f1381ea03cc3154f0d845a07a42f982789de7303c34a443981c603fa219c4390b6210ca70fc3d7072603f47bb83a49bfb156c0f04c0f8da2041a384c0c1005e010407186a888cb16cc2df843488bf117c23246e58bde1a3a352c6a50e120a6a371c35906a20d5450d42dd9f92376c607907305ba3c0c2948f0d2236139486d806900ca0a9c73742dd9f92376c60782dd1cde037c153806909ca3c342928f0e85bb3f246ed819d0336303c839828d052e0a4c81183831f6e3b3c789830f058a0b746fe80330dc6387c1078f6903de3bcc0d2804507ba431c3d046e38086069c3d086e50993132437146b9874a1d0c35c511ba222164a88bc06509c9445606c8482a22301a4272510b892a051c27c4fc9981e41fc7e48f031e1a148c78751098bea3682881c621094d1a362fb836b0d1943fe2d685b708693f2660780dd0f3a17d43e9868d0c423f241b590fb834643d609b84a69f933f24146829321ea41fc78650f591a6136c46e4f778e861b3a6d7c1272231303e8058c0f0f3a3c0c6d78293051a40e48058f76a1e73d4c878c7310711436e7818f798bfa3c4a372c0330af215c43724f7788de2342607cddb181e3c0c2938f0e9b7704e418a4db180ce120a607cdaf201611f41498299051a120c06c8dbb1b6201bc6074dbb81a631ea6d8c0d90816027c35e86b1012a303a6d7d0391f9130c60788ffc8aeb0f743534481884a10b42e0444d840200cc020811f1f190b6610e859483c7069c02880530de61c7c37581e3061615cc0e242a1894618aa049c0550126361415080df01a2035c6d98c3117a60f7c0378daf21ea36dc20b90f08543024c6c290fb05b236bc1f183d707be36ec6d88db304363d9401b8481090611342278447086e16cc7bb856505020a82240c2d91b5e0f7c2428db285b3024c6c290fb00760b646d983d907ce36c46dd821b1ec90b6601d80931b0a43ec16c821b00d601240238cfd18623264071910309090b667bc82d90816024c6c2803b21f6013403582131ada08346bd81a70432365c2408bd31b76015c02a805919320b2c88581030aea1b1436586ad0d6a0784048824d00da01bc618844f01690b660498d85007643ec026806b042635b41068d7b034e08646cb8397076a150c8884093812636c41ec8db305b22f4c1eb8daf21b310ac2b1c0d90909132635681e0897f033486c44819b763de41f383e31b6636bc06c842b09010f9636486be85b703dc31542d985b20b6a189c0e301f90b6e7bc8093812636d487d84e5012643cc6da42d9862635b410b80931b6a43ec5a282db1b620f5c6d784a30a9e0f9431581ad05b207421f2c5910c9a139216dc0931b6a43ec16d84c909c90b6e87d80931b6a2d142b183e505b618aa1f2c4bf09c90b6e1898d6d05b30b6c16c83e48ac70c4c6b68217012636d45a285631b5e128c2a7862b035a07422b1c3131ada085c87d80391eca0f7c6d980d31862158c0e646ef899613922b1c06f062635b40498db500aa01645a2802b034a06a40d68d7b0c56094425f8db707a210642ac80910dde07821f2cda706fe365a1f0c54f0b290c4e1898c9887b7) (q (ReplayFast.packedGroup 6 0x40443238f569b1b0dec6c6528ba02242049105289869e425a1d7c02b075e48d291dd23b1f4d49fe2ef927ea0330cfc80c52878bae44da6d5c37f070a36aa942c0690b29494e06b92528a9317240df857d2262152430b9012a50717142be85fea4ff11b42ff51338a8e44cc2ff513d868244f489c479f8bc23e4c3bb879f24fe3e9a940cf930eee0964300927f83ae426a93ec227051a44f418e527b8bde19242b55279a27a3fea93bc293227d49d6149838aa4e7075c2b5440d881a1812938c02902a149be07c8150a4db035c04d439987321022935c5770e413f562ef8fd4a4d31e9c1f983108ec30c040ee8760a4cf019c0328314a4cb15dc300526386ce08bc19b433b867616e42df868f24c3188427f525f884e10bc2e051318b8a44c2739ce731c460e0c6cb525d8b8a15f42a391330c01496e10c8314a4b31ce43e452578bc218022a9c56f036a154a92ac5b709fd45562e2857122aa44cc3b1525384360a9a928c0df054d493e2c582130aa53fc613c8ff1050149367dc81eea4973d642c98550a493051419b4335828a0cd23b0c6370bb615dc2af87610ca5491e2e48246a48b10cc21a803b07f1490e7d3914b244149067dc923f8b26154a91ec37b192548ee8a58650a47303441535237836a155291ac5571eb207327e8c5f91fa148ce316849f2102425a918c2270566077438dc2f104b23e4c38d522f8c823c6c7a987010b463fea24fc57d2441101624f840509ed488631d9220a45b15f486ad0d521a544762ee85c521a615f488e522b867e06fc89c917d203148a619f85c524521a8489c445b8bba0d14149845aa45306fc1129148a43f18c42be9098a29b45343005139855a0d0c89c509985fa18ec32941c184020702373c3d70dcd2dee31a909896af2d5c5bd50558c864152818c04d20611d361f7874ca2af19048ab5209867e487a873c0b92411400e1a090028e5703a43954709823a1c222cfc59f21cd48961599224898304cc260520b824a482a7c3c0491f0d092e092824aa30b02fc8c251ab817e46aa8d4c3e32351486609180fca20b02e48824dfd83fa37f2811c2012045412e31b904aa337192490c519781ae485289bc34b0cd50f8610b83e088af100422b50f98c96466a2a3c5c50a8d431e0c091968f7717943dd40f381e6431a866c0b921f1432610981ce9f1f02fc86647ad8196432231ec11b0f59178e31e85e283db08340f64f7d841644da267c03f099d2da60668b688dcb192437241a983523e3a01cc0391ef9489e2fc80af0501455e1ae91570ce14896112835d0639488e19f828d243d480e15e9202a4430c0432950198c5e406290fc351227a467290ec1a1033e01aa90dc3fb09f5486628a86e49e4b08647925217876a009404d521584260a9a909c21b0b2913062608114a4030cfc900521188960f4a0e1c1a70385483e00680a284eb08c413a8084a41b034c228903d830240f239dc5b108c50e962fc8460800f00d439d86a7000e0e921edc5b90b7e119a1d1c3a307b5482e1658102a4131064882405984a2464a02bd05f0b19015602b805500b147a606c91e89f57086c7d552078112021c2e0520581ba1212901c2bb00594806156919d22fa0b4a7c3c12f1f0d47fe2fb836b0d1144fe1a0913ea3fb0aec15e8fbc84ff0fb420e427784fe16e413b51fb8bc209728fcc5d30cd547de067903ca3eb126c28384f6a3e716b434751f1827e1b6c3624b5f81c62d7a189c11b062547be35891d4a3db133478951eb80d2019c0d151e98856026a16dc6bf232503e607c82daa3cf105c8f2c06f23c93cde2ea8f36a3cb02e404851e387260f5c1d2518580ea46aa395c071005e032408e80410d2a1a8c36886db0d62041c084813f027a4614048848920221cac7fa51e1808a1aa28efc19902b91bbe09986eea34704dc8d151dd858a0c3a8dfc139237d476e09c84e4a21f038c08d84af221d4766215847ea3af059408851d580e202428e9c0e3221d47463258511233d473e24a84fca39b04dc06781a2a21b04dc0d14b5f823644345af411382ca044a8e5c16b0345472603780b90141471e22891c581a6120a8e1c13309c9470609c8f6c89f3125427c51bf843a0c5a2bac0450ae9469e0d682c2802f005c00c806a8d7305f48d340118022002420c86b9012146f620c8090a377019489451b981ba11fa8dbc399076946d622584c307991b9e022839320b1016602c823d0746070c37386e90d661b2c047800901f946ce1cb87cd079a17c42b551b18246446203fc07d00fe17028d3c4c7234d0016353800501f946be12b809ea35b082c19951ab88820282354c0310d5146a61c9855b0785413e0bf904ea34f04cc08951a58926135a8d1c03701aa01aa229c44908a617028d0c3d707260f041d286ed0e8d467e2fa868ea30f117c1fb845d21fe17e48c3519d867e0d443d9519b8a224292801c353044a400a805c5112015116e320835705f23c7438044578a1a13da135c45708b61702130c26104d617028ccc0e51c3d092e07282cb01fd090e121859d049507060d386f30dd6070414281dea32f116481e519588b2418a8c9c075013d46460408fa4a1bb02ec86e4b7b913e0d3c4474b5786a60d5c43f4b17962e2d5c5bd82cd1629463e05d8b00a31b3c6c339518b8bfa2d228c4c2c9024a03fa806c11b16bf038c0834a9f8ae2) (ReplayFast.packedGroup 6 0x18b431780ed0df23f644ff46f98696199a260d27711e507160fb81c4875f14ec37c423586d208d219cc5d5075d0a8e2e6876281eb03d4260414d8692053415183389de7010c779535380ce121286bc0ed0d22124c3338fd90696435c9a88ad324ee25329a8c3010c764b542be912f0a8d4b560768a0725aa25529a7c3ef0a021082809c5cd0ec606fc8095261894e12ac26c9260a24f17342b98763224e412a9a6c1230d514c4e19e8f3ea4930acc924901a9faf16b47eb4abb81da2aec49e931313dd495e32492568b4f1db43b987b71f46169c191534b88d210d29a4c56f26754d1e116836ca68b15dc2b989fa8973011402084b8a6870d2c98053418d420c7299fc0af1ea909fe2e783ed04fd4cf62be915922964cee2ef846f0bfd4ce62ed85fe9f03192c31584d71f0204cc7898110902f0e842b7905085eb18ec0218041102e0bf417a53378d223f6299ac53321a2456287ec0e321f93f562e38fd4a507177c2379282a6672a3c94389eaa1a7193486953318546204a997c71925e503b6076866d1e594cb619f82d0a6570e5c1da4b5982ee2d62994ceb11d46149c6d250b981c60c4c08d90b8a64f18647fa53258c1e3fd2991c46f0c094c8623985c70c0941ae78b83b30ade41ac25245518bfe154420f531f81f20b0a98ec3b509554c4e31682b305fa06fc89c834326261c9284cc62f21314c6e32f82250b921e1a98cc54722b24c5e1d084d9094945663169158a54b1dd49794a8b88de11cc545522588e6273287bc4bf24da100c23150d7874212aa84bc5f924493ad626d852a8e030fa4353451986020bca264d2b306250c962df827a81db0d2c336869101da18bc307833d06ba0acc31d92f30e320c641878ff7060248bc1788e8d0e62075c1b7838707120a0c19284c90bf2435c13d85b30cc51326159863b06ba4bcc38c82f3023a19b4380847d0faa3a8c7d487230a4e425c3388eb50b5208ac28c84eb095e43da192c495064907160d384c903894896057827a81db0d2c1ae82b3244a0c0419e922f0e620e1c1c482830c764bcc38c82f103ae1dd4850866d06320c3c07685290a4a1a442ee8eb51d463a1c7fb915708fa11441b782210bf209ea076c63b06ba0acc2cf92f30eea1c641af8301245e428491082f305e21cc426d81fd01da0e1c1c4917b018e4a92912c33d0e0b48947d187dd0b410c961ae863b1fee198c7ec85b1064a089447788eb11c611cc38250d38796135a380d0d30e0217a44f153158bd21c022f9c64d0be615aa2f1c5770bc549861d09152a15b0bf485647d38a16100493087d2a26715f489952738bde192493953138e220b4219bc3370b724b9a988c48321fd4c3e1e3839e864b0d7415984fd02760c94339530d844a455a924c1dd0e4a1c64178506d87da17fc83684428153019c0549046a1cb051c87251538afa454c2a3515b86924922192cf350649439632683cb22b630c426b44ff828e13fa11ac50f04692eb631a8fda8b5717342d546f98a7a16345d645eb8df2409a1afc35f0bd6089c87251f5815e17e47e885bf04f91e0e7a98782a2c7458c2db91f4a29f3c6c7a9914ea61717a433753098b8a1e1a91fc1cd247d02ce06780b28d17192c8ff868a80b302f402c52eb828e14227b5c64b0c551a2e3458f6b25d54c1e80186f49f0b06d416845098a123e12981c5cf26054c1639192b1062113fe24d850709fd4c0e2f483ed21d14c0633585b123e94bfe182913ca5fb3d4c89c51638c96458a8b6c3cb0c9a17c48b652fb8a6a179c0ee8fb08b3f196c2cf52f98b921a7a8c6d18d0f794ba632f872325d119a63488668a5ef17342a552f5855219ac19e831ca5e71c94979459f8b3e18743db8fa325e71f5c8a7459f8b4e167a14ec20d05394bc62fb8fd2a5df0fec8fa468b8c96141c34547d38a161f4a976c4f70c421a3a334c5d7069219a278cc14d1e314bae2838fd68677143c1b4814f06754ba695887b4a5cf192c28a8fc2a5cb143c0a3921a9cb3149c72c52e186020d3c97090a0a5c70634341818ea5c31f2439c8388a52b038c08d9294a59f4b3c47c52df86d64b7628b919ea5b74a2484090a0a4b349641c752d9929215cc4a752d7850a482296ac34f24554b4e0cc815a9817302c8828c74a5a3020c233479f870e1e7c39b52cf90a64adc46552cda59a428295ec30525794b368a187bca08b0d9c82251438c76450a965c65f056618ec86890a0a4af17bc2b44755851a495a13fc75504fd4b261a8833f060a43cc8ce52c788d2117a95bc64b0bee4ada91dc5db0aee18dc91d52c58ba6155a961c5150d1d4b0628b86e4a57f0a3495f5223860a488a95bc515256d4afe2f08604a57b0d142a4509d86d2427295dc64b09a54ae62fb92b786d61a3a850c63b21414ad61fd8434a5670054365413182623fa284ec14521394ac62d3861b06391ade18586b701214abe34986aea55b363471552ab87ce1a9a954c5f908c515462b783a10aa11ade38f86b6a54f0d9419b52a585361c1c36b52a3809601342b652658bb64992950c6dd02794a7e4b0828511dd4a764a08285132d36366c68e40a5371f3422e52998bb615dc31b855ea52f0de41c28db6a52b42ec083529381ca03fa948c5770c6e194a947c97512ee42a44be528d869a4742490c919123642a449051df8276477a80bc0290056405a7abc65f0566)))) (q (q (ReplayFast.packedGroup 6 0x14045258e6906aa1a0c720401192a60d0400889a5053e0a141818a0525ae0be45254303a50e0d2c55082d58a0238d2008c953068221240088ad10ba644dc5028a4b061e40441a782f90e4a1ca47a9913d0eb21dc439888c305220a3c1c492b706d6066c55f909f1d0e122481d8525154212d41d986e71cfd00467c8895306820044502928706962a842808ecb0d063e1475d40118682089442680111ff6292a008c1bf0c620ab42e68341044a1c9c3928729200e1bec38887710546152c40e8249265a0b5410483e306061aa40728491002213b27c8c95306821be47ec8a0515a218c40df8a4b202245f486f4f85869e292a797c05b0d4e1cf435f920f07853cae30c8f908eff1dfc5254f1987ee4aa2746c71125e5158632185609b43100428588128d0f188427a8686973b19149244ad38a7a19341e585f121a618ac2b68f1316112aee299930894ff0d447234755a33a12343aa45918a7a14ec2c84a7d86963cb22d5c5330cbe08942d5439b8ada0e6c1e64a7b842e073a539c2e505c2085484745618bca1582536cdbb094d299603d802c88f70d0418e40ab88f602aa34fc0390d3e15aa528c3010b8a15f45284a5ba4aa1a3a528c28d0bc2453240fc639077e179440f4a158c7240d24e2c63722cd25f672885451bc50a760688265053924460b391f6918315bc1db925691333e6c7e8481f8ae6454240ec249018609121e3c3c708b91ebe31a8bad218245623c0c3570efd1d5e141827c8e9f143c95c46b78182066c35b474b81c6046c85d46e18ae22302286c50d118519d62ee86748d5715c499c469f842e1652337c4010a1613da300d20724dd036e06d82a684ab095444c4539a1620c4a27ec08102a1123e182862f0ca5097629583b7258d09562478a5b04ba095453284fd0ef63ea481d853889fb29ec2478a5b09fa14e622b8a6c89fb0974239825514ca140427e448f84ba0954532846b091e29b481d85011f8e1de427ec66f0a55123e12a8a652216143c53f863f16ea1f5c3ba8495028e13f42d89137138a29f41dec4db1e3d0abe1498fd484bb29447fb8a7b0c0229f4348825d14b611bc2ef848f04aa299431c84db0e921d5c7e3881f103a197424482bf07e63f7c1de84f3088a03a403a92870dc2271429c82af0c5e1aaa12eca511fee1a4453e8a7b0c021d2437e825514ca0fdc2fa8517142a41e453682bf076e117499f846708d225f404e85e1051a0d5412e874f0b3a4afa300c25514ca1804337c4db14f9180652887bd04aa299453d8a7d0c7245645398f172236130222bc49508ad14263108456891f4b9453643618c6a19ba12ac25514fe29f41b08abb095e18d433787d70eea4bac5368493091e294494389c50c5e0c1432a84d9094d123e31a866f0faa3ea41f987db0d3a1f643ae850108d640947fa8f2f09de110c247849109be01d41e292a10e8d0d8653d8a5b06c20fdc528840114da0fac50a825514fe19042498abb0b8e11cc280866f0fb21f6c3a9869d083a4c5c295436194f6285452d851304aa29fc3208abb14fa24442e4836112fa3f44234866f0fb21ddc34f43618b923efc1b082870fb244743bb8a730c0218142b78f1708e6294227fc1b305850e360a38f3884ab192c28a838d233e296c53d850914a211f42e383ed0a2a192c8cf8a5b08de1a3c2db92b712fa2aec95f87a504aa13fc53642558eae197476c8b9d088a09547d9450995a61454325919f14b611bc34785b7256e25f455d85091f2a29b41f992bf0f4a1ebc3ab869d088a110c04e83b70926064c79592ba8a13145495b897d0c96467c52d8a7d027611bc9778a6d07e64afc3d487a70e961dd47d484f3090e183c30a931920d629ca1c6d2b712fa145455d834d142a0e340bf850914a229ec1468a7b14fa0d3416e86810e9e1e043028ad38b9224423c0c46908de368452d474f86021ec439c874e8a1325f453d828d0b8e11cc3028a7d0f521ec431d83010e961dd439c8387067a124c8fc931914e50e3695b834d071a294453d897d051a285453e850906021ccc3a7d313070d1426180863b0f02124c79f833d070e1cd43ba931920c229ca1c6ca7b256e25f41468a15069a2aec2e384730c0a1e9c3d8874f0e72142453d84730b8e29b49a7808d14fa0c041c6838703320cf40af4abb94f617742f08a7f256e25f204fc06f013d281e01d804701a23c924aad04b0ae641ba2a9c62f0e221dd486f855321311d8e1be8e8c829b3c640a646e1802a1b8409e4717845e05149534347868e422230ec22f210513262448f9089830ecc256448d8eee1c9a1cac4ad092e0ed217ac0e30d510bce1f7878683731a648d6856a80ef187407680770c5e130450340778ec6187403b90d7067a03b418081b924ee4cdc4a641b981da0acc5698955140e4a2c808856f0e4a1a643888f8480ef0c04159865f0c7614cc31692d526a215f401a86530f7e1ed41ca82b301da18b431d857d0ca61ef438b82f50cbe14cc3df87b50a860d3c93b8abb11e6123490f87bd0e2e1efc38787230c7618b489881b905660d3c19f9233063a0b4c17980770991187630e834b21af03b486b927723f22b4a86bd1f91299187630e84870696435a30ec62d0a6603b4159865f0c761ed430e87bf1f46127c8088954a1af18b4076863b24c2435c1a08954a1af129c26c92db23be4b823b1d0d70d22) (q (ReplayFast.packedGroup 6 0x11c01d85bb0a7616bc29e85410a7e00e45a483e71f0a2d041048b0d109a414c0928b3d109610d40658079005a038435488431cfe20f201cc047007618940698039042a01ac09c84a6807314f43d58b4707ba2a84570802f0a7615045a0884d03a600e459e82c51676030c586812502061b1c7c847ed95422dd43f68ae1167a030c29d853f076a102c5658b0d1682049404a86b30d92040c162917522e11fb629d854114f62afa250c3b50b7616bc06e84a08f3b150429f804700f21e723d5c44f1f151e7601681ed8c4a189c0b6816701f5022e29d853d0b190146540805103da022a361c5e10c9f171489941ed950207b456b458f89ae139217ac2ed16bd0b8e05381a284a710ec24141ed88761e72045c53d08763e2c5a3844116922d3c29d853f076a102c5508ae123ca1acc3648625161a129c0ad83130d722c8a028ca810a7a01440458b471f1607b42258b4e83db14f47c5809d0b6a16ec5a4846322e62d2c2918b4c81172a0429d853f01162a841da840b03da441457641ed9542037404e803b03da013430f86250c4e129c525902e83db013482680a782823b2a045cad715010146540900f20c2163c0288ba107ba16ec1db85b5013a11842de853d01162e2c0538e4117222d9414082571319029e5c58ba1013a16d42de853b0a7a2dbc13e8253131626342b8898e81172c6c2dd85b5013a1184313853d0a82022c0f68b91014e2dfc4268b5b05c60b2c4f040a78a7a20ac01d87aa81172e8401f809d16de4604103808b026a16ec29d85af0a7e029a045cba1040e16ec29d85af0a7e022c09b80a7876a10d405180d511862c9a045cb7f174214ec29e8b990c9e2ab473f8aaa80a314ec29f83b508164414550803f15e60f740288ae7017a081c04580a7025e059489140a795422b7456d80a382360bd2045c0bd154200ec56f808b15ba432c35f86c915dd022e56f8075040e02f41ee80dd007e02740248f87025e022c0708adb0d5204945748f6d042a2b945718251034e028c6fe86f30d8501465508af30076213c56f8075014e014405086bf0d922bbc56e80490f562ba40928ada814f2a8406e803b014e09345588ae50ab6095c5758f41013a187c31286270a7a2bc40bb87ed205d213e550884f02d62bc2053caa1013a00ec56f8075014e1afc3648aef15ba012404580e101fa2b6a427c0dd2099163e2c780b9017a254c5508b7515cd163e29d853f076a102c2c786b30d7e47944a98aa116ea2b9c42780a4a09b189487d484f849a09444278ae48b1f14ec29f83b5081644144a98aa10b1d2bbe1898ada8b1f1b2429d853d0b1e413410b8ae915c6482c56d495392a62bba830c53b0a7e2d2455083b515c2102c882500fa0c2403c5a65061950211a456b500f88d22a04807906115af254c56b506b84061aa2830cb2f20c211a456b50618b5e055c335500f8a4616ec23485af20a610d403a895316962d3c58691ab01ca1afc364831301fa2c8c08c900ea0a714ec29f83b4a09f1aec8c24aa18a7614fc5504113825e044a01bc04901e200da81ac625094d4076880808e900b0bbc402501b84aa29a41df8a5e94cb1ac48c140378a8214fc01b8a6497bb08341328bdca01f131c272500180e2030c0474fd58f7e19427e8c2070ae93efe037808e9f5f099c8274f9b8d8e46c27cac41701293b8e0728ee2878b0b3407f40139bfa156c00983c49f23010c0fe86a29f0b150429d90e09e8304bc4614ee3824603fa0efc1fb05da077a765c1431f493aee1ab89649cff15cc2b880109c8314f42a0820d03dd3876800829a9bb319142f3835b2461357e5a78b1f15e21c245954b9197222e842ad8b64841f14f42a0820e986305cc7af478385461e0c89c4b758436164256bc5bb0a7616bc29f843507692b46313853b0a820d2c8714acb8a7614f48264abf95c22cf411e8b38956308345ee4aaf87b21aa2550c42b07692a0631284aa94b72e4c2938b90949714f429f84cb07a128162ed85df155d2696066806a92a716bc0ac866a918705bc0d1484f84222f72426c53b0a824322425cb5123162cf2424c225055a0e141bd9341204d20b61568631044a06fc813901d05a100260049218903b03c48c8455f8c6e18b42b990530abd1eee7358ee306fa376239dc5ad0e751e563dc878f0f751dfe7778e1d0ab6164c78047298bea0fdc23343618bd20d8238ec05f09c915862f786492545152e1e8933e8a1b19041ab900e89f7012402684d6867720bc416802c829f053c19d86230c52296a276c38306fa3af212dc5ed05660d3c32381dd0ac21e343ca872304b61c7480d8faf1f410c0e1fb83ad261d00461818a8100222b2c427884b02990c0e181801115964bac461430389f614341818ad70696254c2768a048a1b0c0c79644fb89f60c0c56b8abf00222b2c5ba850d156113ee181801115961a4483a430380222b2c27d83030276004427c8aca893705ec61843fb89364392181c01115960c0c1fd84fb8a1e230a1fdc01115961ca455884fb07f6152a27dc01109f62b2a394c0111e822b2a2a5caa108fa11ac6af430380222b2c0a388c28023254c1818a8100222b5c2a583530efd152e1818a8100222b5c2768a7d140913b63ea872309230d4c89c430386923cb4008c01115020d2418189a50e2e230a181c24d00222a041a486671e7e254c14f8aa1050a) (ReplayFast.packedGroup 6 0x14f407d81ed01c60c4c365917b0d6a12bc8f287cd15d907b681a81ed172a292c59541eda2e62c9435c8b3080a300e45409035006e16f482980a7024600c42058045076e1a8c1ee80510c4a0b8c35986c90626022c59b8ba90d7207b2171c0391502414c20580a70b5e16ec21a80510c4a47940458b37160e48345d440518a7614f42c68af2806f00e4053803d150240d455082e3149600dc52d86af008a46c436586bd0a4e01445b746bd950240d4053803915420b8c01b86af23621b2c2de86bd1496296c02281330092048c018803b17360f648c28f8d160607d44d242e395022a8401c80a7024600c401e90350f561b2c1718b9b16e22ca40208ba522e6296c1ec8f8d040e08145d38acb17050b8e5408aa10f561b2c01c803d206a149c5b78b27173e01048b98a5b00a3014401c80a7024600c45658ba105c629ea3d5c0a700721eac2938313164d1eae0538313165116f654080a700721b1c8d890530816002418985bd15421abc01b8b270a4e2ca2357c0391666149c59a45bda06a2b7c56e86b915e1002635886c700110b8e01e853d0a8207d40f78b60800b1b240024253807a00e406480c716dd029e81a80a722e62c7a053c039163a2c640538039007a2c4c1298b2115960e1458a425395022a8456d8039007a2c4c063905308160b8c58a820f04a62c440698af523ca094435786bb013d0b8e01e8b13070a00e2129c3dd007a2a0481a8b13040e2a8456d8039008a031c829840b033200ec09c825315ea011c7a78215161e08f43e5815b023a20745854253950240d409c803b1eda2c442ad8adb007a2c4c829840b0b6a16f429e809d23ca094413d86b3100e1bc40358dfd042a069c58740fba06a2a0429e82530f5603ec598425395fe45cc58240fb8a7a1eac9068b94807b2a042d790530b7600f421a8b750072066401d853d01f6011c3d58bdd109a2d4c171920d103a2ea45ca83dd1abd03ee07d825305c5189606091b10b2342c48ea42e3807a4b4c01c40fb81f616bc540903520a616ec01e843501be102c2da8b0515e2479424186b308ce1b2452583131655094e07d8a81206a16bc82985bb007a10d45ba80df007200ec8b986b904a62b645838aff15ee0f74384820903fa2bf48e08afa84a703ec54085af20a616ec01e843516ea037c205803901760b8c129910485c745e45798aed15ba0f7405181fd1c822b9207dc5af1502414c2dd803d086a037c2058adb163e120c21d8451220a2bd201eca8100722a8401e8952814f149c58d403d807a055c5408aa1206a00e405380fb0a4e2c0c59a8ba5236245cc362904f14b503ee01c8a811542029c1718123007a055c2a0853b219240d45ad8b01166600fc5cf917316ea296c5d0820307ba1e72053c039024600f40ab80d715022a8481a803b0c4a189c023807917ba3e9407080fb0266292c035859114b607d410d89e10d520f641ee8ba0807b035c2a0853b21922a045509035007625540538a071e4a16ec2da804d08c2012c01e804900720b8c091862705ca14f452d898b16b62e2459382cd21fa203c1df880a931700e429383d916ba2ca45b381f70145029e01c8955024640d42a0853b2192029c58b81030d9627844c5852716ba2e0c5d2820122e62e4c0228aad87b23e324c5c03915022a844c54a7b87ba3e324f0c19d0071262e5bf83811711255601c8a811542254e58d85271639230e29d8541039e2d52427cf492019210e0688fae907b47bc35147ed81a240f2004c00901211e7607286a88c3f031c0608ae68b2301140218b6289430d4c91443c58c5a2552171c0c9231d029e0188033161d01461c28b7e80732a0401c8051206a033c09b80a7034507b659683dd1649070603c808102c1029e023803b019e414c2dd85bd0b5e150429f81670f3a07b421a802d2042120a028c03900a2029c540413185d62d7a053c0a70c4a43d2053caf5014e0184024804b15ee2bec5688b5f05da0c3457e40a7814e068c01d861f0c4a189c17181c102b204c481741c1a0a600ec312862702c2025c7d280fb026305c458240a78a7614fc250403980a22a0457c803916ea2b2c3f68a8100a22be401c859116822cf41028b4901962c3409280310a7e14ec1da8047007616ec2d785410422085c59d8b3922e2010c0538b4b086a01e401680e101fe1b2c3668f8d03823dd41768a4b1645029e26c9034807300e4069848308a22d3a01ccb5116920f9c58680a715c203140988039024a049c5a08a07169500e601c8b3917ba2cec0218b51040600cc01d86a30d8e0f1488c8b2e878b2f7459d80d1008e150429f8081103a00b459180e11de60bbc7d78b4482632d240538ae1018a2c345a883e700722ce410180470076212c55f880102b620740518b22814f2c3405381190236049c5918b4b09ca131c5a740a7808e14fc2a0803b00f200b40708b0d16922d4401c8b390c4a210c0658b3d17ba2cec0d380a7049a099c1e2813101fe1b143568dfd107a2d1a098c2c5026245c21e2cb4516722f7459d80e1161a18943138b2301f60bbc0ab8c0f16861b141e240a7808e14fc2a0803b00f200b406686250c4e2da4058884f014e03ea427c5b50b7614f40c3810f2535210e5a880391672080c5a483e71086011c29f8541007601e401680e10d522c32421c625008a01045a38b23107b292c253403996a2))) (q (q (ReplayFast.packedGroup 6 0x7be0d881ee931b04940948c7c929b37d41658e9e92970ab415989b8925f11ac49740a9815212124a4c1b10ad9251e33185b1239d23b646488ed11be0d6c470454f8a9e451249fcbbf17ea0b2c5ed4935836608dc496c0210585247e7dd81af22d9243e025821100d523f60d681d291d717842ef85db13191e2631287891e61235e855847308de293242fcd551ac617f46b242f18c820bc23ffcd971ada0b2c64c44c994360aac4e542358992243c11a8fe4899308d459e894c84b72c2c172423584b6243c11a88d70ffe25244a5891f11d6217c1b484c90dca251c93588fc923f096c487909d10bd1ffe12d890f0ffe247c0a6893e846b096c48787ff125a24fc11a885e925b096c487892d123f1404773891e925b24b45a0894a925b197412d890f045e0d9c4a590a50dca23f43258947126a14d426d848915ea3e0c475425b92962d0c5a38b4511fa0c0412d88d7125a24fc280891f250e217c187836b1d1124b659c885e84b723f45a18319049a2cd449f8b39092a0db433786e522c624b44a3825b12692cd65a38b451296140459a4b47869e23f25a2c85f168a2ce449f4b459686217c5a28b4711ae0dac7704b47926a252c4a4878316692d1695b88d7053e25241468e689687252c5a18b4190be132628a850f0a2e24d449f892d09b613247e38779168214aa5a1c94b10be14542878935127e18e426d84890a02247c79f9287067a23ac156862f060a0ef43df87bd0e1e4ba43a482d3069e2d7c7ef4b4188de25223e8c4db0fa12cf647e80ed12952ce659c92eb12692ce659c85b1028e473a59ccb39129a2cee287910a967319ac1a4890f06a62ce41a588ea967318fc33987d70eea0ef44a54b37855a0cfc18e4b35923e3cfc943834911d62524911890e966700dc315431f9e3e420418f4b31855a022a17ec2fd0c761952597c5c708e61822596cfb903d510362ee822505260d4c1a09003163e43a43d2840c832f064c0cb819f02292cae15680629653038c8c44b27819e431a1fdc3fb1e712c96074813e8fb70a4c14289868ceb1f6c33a90af00212c8e4e38913054629d258fc2250bba0a4c9839246963b01fc04d47b3871640243d948498c6206fc424882d15e60df497e870c88cb026423242f38cba0bca58dc02f00660a4c12143a586a249f2192c325074900ae01581ab24be0ed258cc0e902792c5e17692948fa3190c1df85e507e612243e88442807700ec7a74b1580764872589c03b1ec9053601d814c846b00ec11a4b11807647f2587c03b24052c3601d8f24961700ec7f64b07807640aa582c03b1f790fe601d83f8960700ec7e24b0180763db2016c03b005901ae01d806a8c3f2c0430f8e5b082a393230fc4190c3d2c065f58be708262f9257fcbff047a37c257ecaeb0f790cde0a28369066d2bee88b848495f314cc31882ab0f692bde08f8106955b01145564acb826a2b2a004c0c1001121261a08848903f18b440f45198c76146241ec04510791e0e2808782905b0d0c4164505819e30c21cdc5b707350fee28283fa81570fdc055435b86b62e723e5c62d0f9510e608d8438893b02ec8c9414f86d2053a181c49d0605027e05c809e95eb18bc96645498c5e1522579c2ad26592bc6316915295df18bc95e4aed8b924522575c62f22852ba694b8d8c95cf18d486a47cb8c6a48b224fc62d093d1b9e1ab922e812300d437340078076086c7cf4003882a001c3598091000600343e54aad81922ab2572cdad06f639f2571c5d71ee12b861a491f895bf16b42d8846095bb038c08d8e1e95b7055c79f4ad98ba644da56bc12b02521952430c5231b95216e4308859077e216a3dcd03b206e1ee201ec1a700792b462639094959743140d14435a38a10d241ec3dd10991cfe017883c87831b0439f80a1001a0f021d4c39307ae0ea255fc02f01721a52558c3bf057d2a8603385928f1f15743c78442950300ec78a8faa94b70e141bd8e3c949703048ea4a07806200bc5db49e18b8a18e426d933c934b18e426d91589317177c3bb875d08da41b24aac7750e3218ec17e909905e215bc93947c181021f023c1c47320763f1c3bc8eb4811718c41a182250116404c1bc87828f3700ec3cd8fd292a70d0489c830521e5230e15582fd0c491d8e3b18dbd06f236923b1c3850ec5213601990b2903b03c48eb410982420422214c4cb085200a41e8480f85d64032403c03b05c244843148fec8f9700d420a83df20b11eae6268e4504ae38123a1c5ad0d111af61658d668d5f0ab48ce917d2659090671c8bef0482378a312c631214d187e20b8e4a86bf0ab41af461589b23c7a2f5c2ab00c516f678d870c8b7717747d3452f8a4e1812051c04101450b8e30a8fda83a3074421b40638a663f7201dc063007614bc24982e28a5f00ec25543db892612aa171c4e50959094e297903a849735a41668d94841f18a425541ed8c4212aa0e8c3f7090503ee05783db244d029e03780b9203a027a045c2a3068617aa028c0d3089e120a01ed023220e092a01cc451090500de5408039007a00dc30f8aa104a500de01c8037014e048c01e853b0a8203ec02881f503da0b8c35986c902060b140e8808b16a6083c3a141ed83ea081c10188c281f700dc0538a81206a414c205803901f61894578917315d903ee01c8a81006e16f436985af20a616ec21a80a70816) (ReplayFast.packedGroup 6 0x5c6678cdb177a08fc348928723f208d42be8571124a254420c925726563362005cb83001e04d40b28155002e126400580cb0d221e8414b8b9388ea028a3d0cd3306ea34ec3418d48801712640a98155026a0b146038ec502ca030c11f8d43062614e4365800b00de1ba43d08c711bee011c5c8c0cf042a01aa24cc15519a21a441ba8ce70d06335a0b2c03702ca12625c4cf050a4e3c425c1cb8917052e3e08a867d1e252e265c48b86971708541724b8980f6003c943926701352e1e1a5816297070d2c0ae4b7f96fe37346e985231bad2dfe5bf85270a523c225bfcefd0a4a3be227ec18109f92dd606380cb1b992dc6651837d19ad005e1a5801696df15f42b88950964308f404a4a7b852608d2403c03f18450e8e5eb80c307451fce05e80c3175d042e071810a874735d46828bd703fe08f41d180a2873b0f74051425ba0c60f341ce84aa83834ae405a417b87d2028a0a0c06f0a71005e007817b026a037400b8161038212147af8143028241fc249831500c2085412d474599d62d946a641c181ba04d40e084a686df0a4c14687f2802f037409a8017090a436478b84ab0c520b948718215003a468a00bc4a7095a18a41728215002e47a21a3c0dd03bf4a1c242417b801e058c06c817b0272077c0e0c4850c523c5c17290e3042a0074035417b82c6057403d91e9095901660bd8ffc801f0d2c00785fd06de0d1c02c80b7017a030c6288bf1008e0704403809a80b30d1c1b7800f0bfa39d417086d500b204dc662874517e2058411f83751d0605a407981a31a56033c29c806f18a11d1617086290956035426e4059801e17f41b78347198a00c410382c51b3640cc09181030d960eec749834b00b20b821ddc04514f50d1e1dd83468e3f031c0618bd086df1c7c1b78125058a040c36586b50d8a1aec00785fd0e8a1b5409b8293051a0a641bc837f16420d2c0b08eb917f605a404781a300de42f2590c15902a6035475c8d59034605cc8c98c5a8f270a4c11a85710c9e25423a2c71f07770d2c1dd471f870a003c1a385fd0696183a36ac4a70c520d2c17046ad87c6028a328c0d30909071e2bf81c68c1f0dfc6d4456981e204521b7c34b06de003c2fe83bb06fe333a26ed28723f2485a1ddc2e10c52129c09b84ab0c46037486c81a3090a05840b58143100e13ec272436f870a003c2fe8c9f068f0d2c170862903bd09ce1398f7c83bf058c86c84aa801f0d2c00781df1b460c2e1c18e7a83bf003c6d541a98d2247cc3354059809a058c0ae862900f612ac1cb8b0e801f0b14007830b199601640ac815517ee355c75780c301ca040436586b523aa102c20b92051d410166665804b05c20b9c73d86230c5206a41058f5d00b2077c2b48d2f17ee08fc061853900da01bc0388b0f18ae355c1e4891086170d2c185800f00960b8489082e70c4618a415d81a904163d747be856903be0d1c139836f06261b2c35a829305320dfc5fe8fbf18bd0dbe1bf8cd0868f0a0c1b783bb06261b2c35a829306f20d1a1ddc37919ad0dbe3a284ab072e00b21a3cc0120023572185c00f069601641bf8d3283bf468c2534059825e012c89082e70222082c0d0806a801f0d1c1628b21001e332c70683130d8a1aec5b78e8b00b20dc475b86831d6501660b481731aae016462b400f96420a0c0fc82c5023e003c18980e30d8a1b3436886ad0e3e0a4c146829906fe028c0ef82ed02160c2c0f28643077613742ed855d0f2619dc3b387c50ca2183c25a41df9c2205640aa8bdf1a9e01c429c400f96420d1c656829305320de41bf8cd719a233ac0ac81551782323c038808f0d661b54378800f0d06339a007c2ed023e0dbc1268107001e077a5b7c2ef25292c865b78b211996321c097837919ae33ac0b7849896df0d1c1628b7516de2dc25bac29905260b141bc812506fe040c36286cb0d761ad45ba8b7f1a6605640aa8bcb230633ca5bfcb7f025e386c5c78b8302da059463380591ab92e0e08b81110c960af48b54b7f82de04bc088834b22412dd61a38b7506e205bc3488d4c96eb1a447744b71970e3a2c697812f02de0dc408b81110c963c4a5b7c29306ea0a6473d815902aa2fdc6ab918301ca1acc36481008933044408b82bd09323dac3484b679946028c6824b65a21e13920fdc043007e30aa0fcc1fb16ca081c0fc8e0c96cb07ec6ff81fd1c5d07ee0fd8209040a38125b1c1fd041235e25b0cd7f03f6368a5aec48101352d6e7bb83a896ab00fc22083d91e5d2d4e10492aa83d7099410681ea951b0044239846f151914e629c808e882b0494354441396a6105460684131805105620a84171dd92d4e7758c0908323bfa5a8cc4f0882395a5a7cbb50882301257fc41708824412120c3df000508ee120823b15fd2d362e382270bc20a345a243c78bea14441e3477d88d614ac3be877b0eea3ea49928654969715bc92b46a1844a0d0480886a115d92d261d6802c968f16347c5924a95eb1e043208af90fa9205e26d8af48f37171c3bb8753083a205c2ff46278c4e1e6a5a2c65d08e60fbc30287a71f524c9c188403b808e00ea5a1c1ab03992d0631484a48e8b0204043827c8e131c241ee83e307ce38f471d8e3f072e46d472147098e1232c2009c6ad0e8a004a59ec0d923b12ce688b907f160d1ece1a8833f0f652cd63158a4d926a1702496c0231259)) (q (ReplayFast.packedGroup 6 0x1045f84beb995e17f4665479d889a15ec37485fd0a4e3aba374c0c91a32377c7178d510082080c1f3879c889b36042fe8da2838f36247bf8d01193e37346b782cb24161b2c14c82930dd2071c2264bd98bfa0f9c1048ca7014634225e3c0c90bfa0f9c5e385271a452f1e10080a3179515164968150875700cc2a283e307552f0e213842f053e17dc27f4abf957e1aec8664bbb993e1b3622a80a31a0113fe31592f109fe17020f1d1b321b237146808c9f1b3637346b78d7d07ba0c4c05182cb05da078c3664ba5808a010c6894b8b808600fc60e4b87840208242938dfa96c701045b1478b8096083403542fb88d211541f383d92366371a125c24b05920b2c6b542c78f1632541638c90809f11d45c3804f05f62e2c69782031a152e2e18986cb1716315c4268c3a97172ec42938bf285f7080410482fb16be34425c3c03101462e1c1658d2d18422f1c8f3803f20092e1e05180311786306c6878417007e00243514b738a4e34b2282c1f503be1412173c05305ce2e1a410c47308de20825b1c03f18312d8601f8c2496a717d496e8600903b00c45b946d59d460dec76d43e587ca12720fecc931aee36440fe8c0e810302040bf81508d5b095c053457b824a048c08d8cfa8a0b2d8c5b04127996e397c7258e27024e347a0e7c1cf196d0e5e08f8002868f161c2c0857b159d086661c8bd900de2e92080ccb7197e2eec65781011965077e025806a824f08243564101825208241f18002812b0bbc5af4055991632241bd8c8c802f364c71c83811c61002e005809500aa033c0ef400b8016049c00b81011cc239ac2918e668203005c881809500aa033c36a8f5f0a0a05d40804017812a01540678047026e005c0354101869606a200bc017012a04dc02a80cf0346059c08041cf9c4e347c58b8e02824f025402a80cf054e0d2c10c411382263c141ee8ef082270f9c1ec8ef48207311c6268c0d183d015604a8347012a0e5c06d805500160d2c0b081cf103a049c00584a70926044c0818c49188e148c6254103858a002c08186cb0d6a129c24b84ad23ca102c56c83b4903b2fac5f3852317d10b9e05c80c5188d073e1cb8dbb06960e5c17382e105762b640e74127997232dc2918cba82070c4c08181271a41163e017803f23ca1acc3648bed18fe32dc65f8caf023e2d4a1cbc06900aa02541a58161171618a440e84a7072e12aa10cc21304320b9a1cbc6290c460584034806700c2068c0b58143161e0e5c2c74bed8626040c0928d1897631b1436586bb0d6a472423691e4970f2eec5d88bed17ce2f1405f8c0c80ab015404a4017812a03540ac80171715025604a8b869857113c12d4bc1978203040648be697832f3c0628d8897672f0461680b9179d2ebe5d98baf18552286239846f11412ebe06280bf175d30ae5ea80b918652ece06080c901762eca5facbf5195d309e713837b1c7d308e660806916ca349a15ecb5f1c4e0bac71f401387ba004a04ac0950696019c0308b8b057a2c1a1ddce5f0776394a04ac095170d303e6c48d9119f230361f380a2980f31bc2938c78980b328466e852719c5300e628837b18c5203e6288c25101e318a600ccdf0a4e33925fecc830a4e3212384c20906f61c245f14bfb9c5e0dec7224bf99a320dec68d4bf586f632c25f8c0e307ce41aa5f2c129023a32025c8c36b0329072e2938e6a812b02540e5834b17212f7e73485271cb92e466dd815d00f62e425eecf8f0f5a311a545ca8d0afa2a2a5edc52718952f2e65d8cb70a4e324a5c8c2e705c218a415d84ab039e3c5c1d88b91160d2f265e48e591cc52f2629485251cb5072e253862903960d2c5c5cb8b05c1072e04a834b039520f660d8c27107a308a5e0c0c101762ec2536ccaf247a32c226ec34f06aa21aa0e5c4a70c5212b40b1815d05ca01ec26e81cb003a01748718f17160d072e24b806b160602640e583b489bb058c256806509b91e866608d2717de14e40378c4e8c131494735409586960252303c6090b2e181a04aca6d092602548ed87a094db025410e8a6c812b0d2c04a4ba18ac217bc5d0802c977f38c46c9837b1c8d2ef66c98bb59cd62ea62938e60974f0a4c14688d4974b2f6465285391a0d0c5602f831483a307442424ba180fe481c0ad4b9f82de135a5cec293051a23725cdc293051a23425ccc7db051a233a5cac29310c92e4602e8b0e828333145f88c51028234aa5c1cccd1a622fe40a08c5896170a0c816838306fe369209acea3070a373a041c047010606ac58140858462021413d400b80162c2c09a40bd817a30ca585cad905b11e8625384ad0c520f8417242bd857a18a404b8b0a8933164c2b0806a826b0d2c09a41659a560e1468041358016025617082e70c520f84255400b812a002c080c34b02c102565c1805582b2035494391f90136008c87180178c521374255400f89260452005c00f170604d400b815502a6002c04a85fd040e33846048ec7018608fc40e8d45014614e41ee857f00de3bc402a8c73009a2e446fc4095858a304467580c31e0a3c447688417047e025435986c9087204046a680e123ad002e5c1815302aa003c09a801702ca002c2fe84990d224a1c3d080b7017a030c7af816717651e868fc82070bfa0a4c11a857f0afa15c4051892512a22f2469f841924ae4cac69e4499801617f45c1815302aa) (ReplayFast.packedGroup 6 0x3dfc19785f511422eea197c56310960af61ed8164849722846c4860f1b35059688b8b1d0cc20572011c0230149035e2fa846308be0ffc1e840a58f0a0a7c936820d0bee01f4140405580822e92011c67d0d02035c24287851e2a49b487b821b041a009493d83cf234a1392009c00b061e008c04b803702ca19fc92f84a30cf618ac0d98f3f069208dc0ab800b076623f43418013075a10bc213842b00aa011c197826f005a038412585170a2a418c052426d818e03245e582bd1a3d092e8768459014b015c0fc819d0a0a15945e5803101fa1b2c1dd86e9155a296a02ac023012e00dc0b2867f24be128c33d862b03663cfc1a4823702ae1a0c00992e3049a3d1c00583b3006e128c31588fd075a025c215824b09c6130c02b805504ee012c01680e10a0a2f2c0528b6508de347a02ac3b30856025c1d68037094618ac00588fd1e8e092c261805709c612bc2b280990f0a1e2c5e181f501c206741368bfd22f61b5c3608055232630542938c0284db2d9407e8ba50d8a1b2c35486bb107a11d424e8cf08497139428d806900be3c5421d8595005a038428280a5840215945e580fd0d8a1aec36880a517b6203a100c0c717b90596005830f02c9078e37281918bee411a0b2c01300460eb404b842b0766128c0058f3f02ae0d240b2806900be3c542ca81d5032214145ef4191885600dc340867d24be18ac0d98237005a093495c827104da03840fc856517be031c5ca8191180217f4557419181fa301c362803f0d761aa424e84750b0a35820b2c42b006e13947b580650d02497c49a825f17be05941c28cc882cb2d940b24013806e128c0c8867b0c56008c33f925f03660eb42178427012e10ac04c83b300163cfc0ab8349046e0c3c01b84a30cf618ac0d988fd0cfe1a0c009806900be04642718f150b2a00b47bf80e10402145c971906303c508061028f7f040246540f1c26f03c611dc0fe420597da327a100c0bd16c6303c3548b9508ea16146e6401389ca080428a8511098643b402b8013017a023c1254013849a1e2c27f80e10026081463e401389ca12bc2bd8b6501fa341467f8cf700261b12197c261053d064601183ad012e10ac04c80370946002c0c884e30c963dac03284d709f61a04589925f03ea0cbc0d98935005a097c13880e1061e02f45b18ca116ca340423a857b0d51064601183b30946139403481390b2a0642163c2e919ed06461d9800b00d207541d681908497303c64940bd817a2f720fdc24b058d064608c805f00d2025c21580991e2a3cfc7bf8157069207ec37281910f9a461c876844d0cf217dc0f881e30f5a07f2226c6e5208e07c417dc1fd05322f720fec08f03f907ee7bf80370d0219f492f862b036608dc136802d04e2078c0fd80e117da0bec3d686a88667117c0ca8bdf070a0a4c1be885b1d0101968e8864b0dca1532011c03709460ccc88b8f6b00ca019c22684bf21b2008c00590c5131a2a842ca91f902ae4b8c5a391d116592d1e97184a30d06434c596cb2d02cb0e145b98164965b2d944508aaf870a33124c6c00b20ca192c86c86992656135c341850585060e141be830b1d050cce251800b0a0a0cca2b2c12317c915367c584d6889b12fc86c802309461134282806700ca035c88b85950a9a055c8fc454da5c62f7c2888bcb11422d9468f4505806e485c2a68093163911360058023089a035c86c8bdf0d06035c03290c517f22d945fa444d89460cca1ceccfb06f233f2193c67d064e18aa102cc99203e32541758882812719e42f785f50cfe446c5a384d6811f11346e28d01193e0e746e64023811e002c5c983e1237e008c0ff82051ad1008e5c983e1011e436425f80bd006e128c005802300ce019488b8aa10b2a192c7b5855923f215345708157183a15940d88b2d09ae0b0c126868301c214140498d6919f632546178d990066046c5aa409396c6024c63e8cff131a2aba049c11f012632746098c9100662d52049c0a306f2024a60ed2e31f7622842824023897e00dc04d8b07004a008c010807b0cc22e84971807f223617d433f8f8b1f012e4e25f90d9011e0a0c251800b066643147bf803700ce445c7b58b932656306683286989727019405e844d0a0b34045b28c9e889b17f460e4333806e026c5838f89242e008403e83490cc21a642e08679234e18aa05ec0cb0179023e005808f066508060fa84990a09023e86c81f5006e023c22683e10b2a164c6b3854d0bde080458e90c51b0111360298d9103fa46b47b74333866643640478c9319f22e4c6c4408f81ae494c0474333866602dc24284bf24a62f72199c0b7090a02dc60c808fa32e1a6490b4035840e07fc10283331bd900362fe8e9080073dfc001811f089a366c242847d1b3e034c21d90e7185d000e0208003001a3724242847d01a610ec0478c36801b00d435386b3083246f40069058811f01bc01786a7157e1acc143808e872f2f3c6c38cf908aa0e5c6c443df87be393c1eb8e5487bf0f8c1ee8e48820311a41ef810101462f1405180031a3930765b383d91b8d306e23480c5181d150647e81d30a8218aa60cc4bf17b90cce0fa833303f10f7e1ef83e71c9d303623988a497e33a3c6958ea107c6081c0514bed992617f46514beb88d22d9c2fe8c0e8f3b149c715430b97d615ec22680c90f3a055c5f685fd06152fb668c8ddf1c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a468c85fd1a5d071e189920b1a1907160638bc081872f0406580c317a902c610283330bfa071c6cd408f802607ec04782bd038a0eac372858d0016058c330834903a2128c03280b1222e1f3457d84830e520bec5fd837d1dc90bee09d84d900f202bc14a82f586fa07a214acd250e1238b20e8c4ab23760742058c01302c60d24330803703f6023c15e81c507561b9400584a300ca0c2c88b87cd15f613942418729081601a408c85f50f8202c4229426f806200cc0178bb8816316345038f7f066602f405880af03e2015417a839d052a1a9c05186b3176e2c8464840b18b1a0ccc0a880b101c209bc02a82fa866735d46d18d9119460b2c1d142fb8b1a3dfc05e8d8f073a0a543548ca0852b030c38f8295179a2edc5e982eb0596237a047c1c503f61b942c68013057a023c2198003086607b4255868f092612542fb824b17bd000e22a82fb066617f46e08bd51a02030c001408f857a128c03286e50f9a023c2c6826b06fa2f7a15ecf150579023e2c68f7f040a023c061847717a900960129270885715c42be8a46857b0a7c2fb868f0c9613920fdc1c500260e5c15e85950b1a019c03481f5043614f4272849321a6120c0fd83aa87770a344c241fb802619f41cb868102c612ac330830b0c0205fc5d781fb07760f541ef442399ba2d946a043df870a0a4c0a043d58a4e11d467180a31a8d0eee5ef81fa8757004c0ad43978692058a199cf7f17820e5c6c04331a4f62c247b042fb88aa36446e18bd71a0a2dd400142bd8cfa1a040e2801302c600dc0ad866101f2481c15e82fb0956124c24a91bb02a205fc95c81d108662ebc199824b020315940938101170e1e7217dc15b057a00dc903813b01f20d3426c800b09460a84185815102fe4ae449a8023058617041da81b107ee108c93d8f8b03d207e45ef82fa861744d427b42bd806e210c14f825f17221704300849520f246dc2554271852e0df4047426b84d6390a0e2c1c50dca09c4251806522361a62138c6e50aaa155c88d85ad210d09ae77285fd1db108167bf82051b12306c5e741c58cfa14ec009800b038a2b842e985570542056c0d8931e838b4b1433e86811e6e14ec00983b10542056c07b86990ba6481c0e2806900be138c78a908b0b2600b42b681b320c63684135827b04db092c5ef82f484972e9c1468293119e234c3c188dc838b1a0429d801302b6058c2e992070d3219f415080f706620ec4251834d1e6e150c00584e509f6469401681b30b82092c869839925d640fc126855908fa30145b288a11a56343468a82cb0389092e2e0813b1f16325c814826b04f607ec26c81e917bd07ee6818b65194107a6149828d1192236446e88cd0c6e0c7a03cc079117615dc45b416587ee1182066cd4316be337a05ec57f0b0a15e456740b58d46028c5b040a5814a3a0c69b82ed1c2902960528d2b05d23452052c2eb05de382204cc2eb05de382a04bc2eb05de35e203cc57d0dc1016e66a8b5f1a6d00e608e81291a55008e29f90168027004c011815709563cfc15e40238026008c09c912a8047008c04b80cd0072008c0098097097e12ac2498427008e01e4581805b0bae102c066867f0d06002c21885bf07ee02d413c91ad03d20f5488d826d01321414093879d178e2f6204cc5650a0a0c2a04bc15d00b6008c34192e30cfe004c005833d06921984255803700fe121c249849523762c74213851b07ee10c42e0844b09ca01a402f8b431606155c11681af0b2a417c0ce83ab03f229b41ef80a317f1016e011867f0d06004c02d8079019a12fc2eb84ab0926109c01c804709562c0c249840b086216fc1fb80b504f207a41ea911b0666081423b8dc11a022b746e2405b804619fc00992e300b63cfc2b186831e7e029433585af1e7e19fc0b285110495016e0058661095600dc03f8493092a46ec58e84270a36102c1fb84e508621704034805f0232112c5a18b030aae06bc2ca80bc8047002c187802315b6016a041c15703f5016e04c8047004641e404b840b0026002c79f85d7067a0d240f684ab006e07042438493160610ec2fa83f7233e109c2e08431010609c40d78c2b09ca3cdc654856d00d204642ca81f9017a067402d83ab974e29ec32e8533070a0a4c14688ed1196237440b88d280b701541ef830b1a4a016c051873d196632ac8d48cb48617393c72a8cbf2332354a05ec1f900aa0bd47b9829907762d9c64d83ab19210266971802300263cfc2eb83490956124c01b81ed012e0264272805f160610ac25580970926139402f8b03084e00dc05e81ed08622f7c2df85b70d1e0db42138201001609ec8d681e922360c2a05ec493084e125c0f6800b09ca02f40348f7f223616542f78f37235a2d0c7e4856c817b124c21381ed012e0264272805f160602f4215c4830bea467c9a38480817b2d8c21880bd19423dec6df857b0775109e78a84e4804712fc01141c1819a01e40e090ec801b003471242f59b0233e46bb82f519250cce199820487a301045c5430b870a0c2c5f88cc4879f2164456887305260c1471643bb8d52028c0728cec866711547bf8beb0d99008e009802302ae12ac15ed1bb160d008e0098023065e17bc15e432f8b26163410b92c48047158c0118013065e0eec37284ab0c521884249903106650eee0098681057b00dc15e432f80264b8c2b18023017a) (q (ReplayFast.packedGroup 6 0x41fa078ce991d5e315c57f8bf681c30d541a889a68127128c1854065800e0164249864b234a038400181a1000e016432591a5026e019448792b7053e124c005815902aa19841a48093006e12ac3478f6b126a05cc2e080f51f76120c078829f020603ca07ac29f1f1640a488480f501e3040414c80f105260a340a08305119103d614f80f308e62e62079ccbd1c5a2d940928bc5183e33bc5d8911880cb0164249864b000e469403280e1a3f23cfc99584aa80cb0164249864b09f6000c58a81f5256e001c8d284af034204dc00581590cc20d2401b84ab1ed601943408173126a170407a8331215203842418423053e03cc736810388de2e6a079c5fd01e60b9c65e803f020503d60fa8f8b205210ec884932b0d32072492691a707a2038407a84228203347c5b28cb681eb0a7c0798e6d08e61f6c49088cf11ee1c8447140f38bfa0f9c1738cbd082a38b202cd07f0005001e0038ad100b103369a2857d13f101660018137000e068c37791172376133402c80f3006e0a8425540598d1e16d47c040078092000c09b8199001606840b6817102de1b9402c8fe109ca001c48784990b1a03d437784cd021e4adc8e881f51b62150c29d8f3715c247e4315815905860694066810105260a3446888cb119a0d3c63241019c06030c71f8c4717ce378412b8f5081e32e7472e40cd80aa235c4c2805b851a1eca02cc00302e205bc15e800b006e0164347864b20fd01660b8816f0dca012409b85b90cf217dc8ad8f13022a124c7b58b15234e1a5c10f400380160c3c001402b805a2c0c1cf401380b63a0c1bb8e74801309dc545898507761eaa001c0030012131c8e140098012000c005802b002601640999175042e16545c7849301990166001800b001200ac00991ad24f60162047d161011e309a015c6e50012002c0158058811f0e141be8e8280b3040408c402b800604cc25180370056045c2658f8080570024001802b07660ec402c815b097e064a02cc03709460124078814300b200b40d68f6a805700dc25180090016023c0ad81d30a8219e4015408f806e128c00480030266002c07881450ad2469c7b54059826615a2007c239049e029a006cea11bee0b2c66f4009801207b401b8003026612ac789800e8013000c09984d90016004c37282bd09ca13348e8868f035217dc1a48009154216342418f3700b2056c0e08193001a015404780bd85262142006c00d0776253466e4059801604ec02c8055011e0bd48af408f984e362202cc00d07760bd402c400d97be0542004c34902661394266868f0bee00dc78991d10dde0af437284a309b21a64004815b0382064c0884009867a16dc2d6800b0276055c01183b508164c4421a8067016e07c40fc800d0012023c05e81e905260de447640bd97f63642047c0bd011e32f440e8123024a3602004c00902c60bd45fd41638ffe36441bc8da2801309bc05e81631ae632f40cd86a3001224fa0b1ca7b05260a342be88dc80b3016464f415199261af46c040d188de277c2be89e4818732dc71382cb1bc1023e0478287046a15f4478408f92be15f44b140599b360b2c6b74013806e128c09986810cfa2e3c3158f1309963ff402c818506d24bac0ad815d004624b416190d90cc206cc22f85c124be1022006c045008600fc61f40038016000c00681390f85003600580130006023c33d80c3041e00dc0b1867f0cf61a0c08c8661069212f48d68101001a096c2b640c3894600dc0b1815b01a218aa047c08f0006002c061811983aa12ac03491288187023c00180c30dca3f848284101865e4142066c67d0a7618ac0d685d32469030e001808f018619f434080130016058c01b815b0656198425580f9235a07449038493092a0544219836b04d9030e10982a7237612aa047c0030016128c0668065011e139403481d4811f004c00183e10016030c06686e5094601943e68f5d076607e457d8101038a3c04047811904d5071604783d4823309c414a4101811e07f2068c0f9035a0cb416140cd8026056c0b180370946000c005867d064e0a8407c91a6818700dc90a821301a246b40e6829f20ca08b42fb82a10cfa0a0205ad0c5090502c6005830e8007002c1878002811f0714061405b86f60e0475c40038006004c0b14057808a201a02ac46f2449013e0a0823d1bd1000e047867f0cf61a0c00986610692013c2ab803503a2000a01ccbfb06fa0e1474540358b2a015c0348ffe8007004c04786830cf619841a48003001b368401b8b5302b5000e0098055011e1a0c33d867f0cc20d2402785570026023c2198003038a19ec005803702b612ac07c849509fa040401a81c507be00e40e284331516003202ac08f0cc2004c341867b0cfe0d240278f15006e083c25e84e4809f002c251803702b618ac07c92070482445c272806900be046478a82fb20c6120c027859522360ec44a48ba0809f00dc07c92070482418c315826f0d32495c05881c5009e0c2c95a83ad09fa00b40d880a500b6033402a8271196d01561a380bd014602d469586c7038d013e05881c5006e481c07c862b06164ad41d684fd005a06c40fc805506662fec5b88475009e2072199c5fd0a4e4ab2185c02307690bee6d08b52848314542838150811f002c187808e801b0e14006824117ed08160fa81f103f107ee6d98d9b06e636a201cc039023a) (ReplayFast.packedGroup 6 0x484c995834b1fd60d2413481130262055406d82411e0607d423b805685f74794880809e85eb09a40984281826e1e62068c5f7045e034414041c38dd6070a134c02322de3fe41fb85d704d247447944269853e08e612f82690b81070677591a11de1049635d809e81c318f41e086d680f303a48bd402381c20994011853b0a7a01e41d740e180460384099811123da038601181c100164434862806702aa04dc0ac80e104ca3f6409241e9860a01520e0c1c101c20994011834b1fb208e48df82f503d108e613284931fb20d2c1a484ab047207462628092824b165409281d081c309940119125038211f4242806700163e640708fd905f5038685480e11fb201e217ac59505ea163217dc58d0b2a36c417ac2111f7503160628f948363424c0d84101841a0402174c06106290b9e4a584c885bf171c206410b8236042a0fbc3ff078d070e0fb81c2829f143c0a742c38ab21dfa15ec5c70aa10a862f09280852b144c569427b8c5a4cd211ec5e50f1d07b6060873e838b35a411e8bd0826b1ab472340b186aa0d4443f40238162008c0ac813483033fdc25f4135826a124c13280231fee3f64255921700ce16540c04135804607042b1413183da3c3a092c135024a2d946a24023826209940e0800b240a138c2498fd9069212ac995802304824694326858d026a2d940e24241899a024a011c26503823f6424984ab076a0d2400584c5004507061328ff6830b192c96141798a26192c96e8185234904c60ad81c102f2059c132817f0ec604c20e0c14702ae05541328fd91fee124c25583b50016051412081c1099a008a0e0c1c11cdd090635c81830f7609040984271830609b2137ce471a4e0bac718426d8ec62efa135c51308bd0996001869084c701d4592424f85d60ba468b42418cc63fdc63d81c6826338c46608e470262349a0f6cddb0a4e3c0a0e0c07b0381049609a885f03da049488c8417018a164211ccf031ef239ba116cce11db63a8c0988d44843314742908401239d07f648b80771209064652a892515464c34512406580ca06420f9c28d0526234a0e2cd251a8217f46a441b19efa07cc15d82de8057012c0d8802a836717142e4823483232a7c54e4181838a0742051c0d52219015e02b8ce90102028c0728cf4824f02fc0658c4e81f32dbc11a40e19d6e377473840818146105469840098012000c16e407b83fa2eca01ccb430b8100260018ff7024e445c03d8008806b46b479b400983f6086457d81270006445c00580090cc603d48ed8427006e3f6401a80390d0a03e40c0850b01022b7c99581b3082603845c44181824e1a1428d84f5043d00e67ec803503661da403c80388013444457d81270006145c0c1816b03021da488d91db084e3f640c881f10012023a10fc093095508660938397222e03d20e0c293038102567238d271c0e0254660421388de20a42b8882a83231da40c841258236049469841f983f239c2100cdad0a4e3b320fec0c70fe5049e09381fb80063fda0fcce070ab6395a0f7c2f92411005e585801683db2fbc60885fd181107160d98527038904d60f68cc0824f049c83f91110f0a056a093c00315f641fc7ec8035222e1394099813903a206cc7ec815b097e485c1008527026a049a0f6cceb0bfa33820f4cbbd114204d2045c871181a215c045889083a33bfc73585fd1e21073e4be8e7083930a348fd41c7974e14045cc41c5826a39820e0c7a104320e145c140c38186073a0d9cf631b2506a622c82650ad906965f091051885058e1fb8fce82870fdc7f7407b80f6026a0a0cf371f9e04668d6839a82070de46c1402b87f22d24015410184c60a9207ac1372395015e020805681e34ab4574837d1d0d0386454857d1149004e00981fa81a308340f740cf892a101483c931c817b18bc3da8fd480cb15f42bb8a9880b30be4515404f8cae182c32c400d843648e2003c5dd1409000e005830f00b200340328007000604dc01b864b0926002c0d1879900ce037406780d523f23cfc335930102c23dac255859503aa46dc99583b50b5a0e848d2925708c200943418f2318f6002447580d1014a079c01e925d136100360328007000604dc00581a3006e019c06e80cf001a17d402c84930a22434c231910915420ffc7b584ab18320ed2006c003026e01940d180dd00ce1e640ac8007001600342ca91bb225a12ac2a788a1017a0404027829311e20c0446f40bd826e068c06780dd016e1e6405e80c2809f033c06e80b7009e3d6a05ec29302820c14070403d85260a34464400d800604dc03281a3019e037405b8067006e1e640ac8007001600f402c84930c960d247b584ab20ca0e8434c80930816003405e8c470b1e2f9a006c00d018617ec14982350282193c070c2f91205034600680c30bf61e4a01ec003026e01940d180cf01ba019c01b879902aa0564003819900160164249864b06923dac25590650d32024c23290ff007a495c261846f079d00f624980371ed6419434c84ab0742192c7c581ef234a09ec34188eb0206034407a80f101c2386c7228d5d19ae37cc149803c81c3038408bc34f10d1040e08b810305f20462081c1031c45046608c896f119625ac91589648233016c1468a1924ba284a08bc4dd022e25bc4658aef12d5045e02d887e820717f407840f588de26f2079c46f1031019600180650a2a))) (q (ReplayFast.packedGroup 6 0x47d496080a887fb0a4c1788927051a233c1b292b7001216f41b5891908fa11bc26e8ed486cb0a4c42b42f18526215c14983fd120e0d4c00588e3067e177414688cf050623dc32082f922ae0bc411081d7212e0d921fec2930cda23dc29087d70eea24941fe8401893e08d21b2c365095e0d621b2c293123211bc149828d119e16f495b892708fa1a4447b840106ae0d9476d43fd86920ff21accfe70b8217e41ac85bd0c7e19cc3ea87231246404451145f98b82002c2fc89d701da26a22fcc3590b7a18fc2fc83d1830213641e845f98c7e2494838849087a30ab419f862f07a2167a2e0c3590b7a18fc33987d70b821dd44dd8f2114a917060058a5286b30d5c1a9835914160d24440871712cd16f62de89cf0b8217e4549452f8a5e49d22fcc66d0bf23f9452745f995220d4c0b6891a8b832a4445185f30b82293a2f9c3690bd7456c1a48f4a8b832a3c50e9277123516f60058a8e817b18dc05e45b98a6615f438145b5971a1a0c5d1447588ea11cc2378a8887c31b8c1f0425184a2387404f45af80ee26e22d3c5df1f65163e24b888a85cb16b42e986610d3e0b92251c4a31cfe26842be89a28947267c251899c87c30f842c745918242474a2c7c971069e260a2bfc2210b7216fc7e091fa848b0a4c1128607048a15bc91b457b938e299c2068a748af318ec8564569974e4a72200c401120d159624992ba895729e403b8a42806f00dc255455d806e2cd201cc03700710dd601b8374847300dc11c4131806e04c22adc0371499155e01b8f68810b00dc0424555806e2c722a8c0370c39153e01b8f6a8a9b00dc3004545806e3e022a0c03725e109d601b82748a7f00dc3af407f806e01fa130c03704c114f601b916a8a7700dc7894529806e1702290c923175623da05ec5350aee02f224bc30100210d7644e835d11191186230849688a70cfc22942538a02094a080c0670201147e26c83308323192c0c84181867e060227fc5e109fd058e1a08b1e8283058c0a0451d8a021df2285c65d15e914162e38b44835317c40d4408382a6020a07bc0f70a8913fe1a88f9689fb12bc38e44fb81be2c3227bc18922b90c962fc832489eb017424241fd83fa255a278c5251d3513b628f8f450a41137626d892489af0e8c436830110f513364b784db12d1132e06e8f668993365c1768d7a898b3b3476485231d8d12f6003800889572d0c34d81d488ef0624136424f8a46149c6ce40998132093c6964113973a004202cc47702260162194c3570c823fcc19442c7858e33ea1f0c35307c1128e2bb857d133500f601e929e892f26b418089ec891b01548514481a2fe004223bc11313c900e68a282170baa00e223aca9508d62aa2232c3051d4d118617c8305146509260df85cd0491104e32285e7082511567d4903a88a718d418282ad06a6453c878425388e6094a226c44d150e11cc552444d88de42d221ac8c114290bf631782fc88670c142a444318fb6248a217c2851271109e46a899712ba26645778994884707cc4c944158aee0c041aa87610c221e42204c409135e0c044fa441383ba0d5415582f90e35103632385ea88130c144fa82f914751016112822711b5100649280ed11ed0ffe8a08605011a0fac9a543f9891a4afa1ddc60d07750406080821b24f50726113835103910f861ac8eba81f7176c2bb92990aba075c1db80fa87771864309861b077613c205ec2ad01790f7e3179146874b0acc18083a487ab0aac4aa43d1890e129a1e7c49721190f1e2be82a2878316f43c043bd8b8e262a11ec3bf04790eee32f85a685e30acc99782f0876311a430343af8a1e13e21d6c6e705f243c21d5c03f157d045e58184a6816302c408b43a3860a0be44464117822e21aa092cb5f06260d5409286c4873b422c8914395872a129a1cdc855069e214a1cbc91509b6242a032c8a100c90cc61988e6886ff01a492843799c6e31741288e0e86eb006400e82370901099607291f12525040e1328da7020636521b9c4ed1c720ddc72342eb85d62bda1a3c3c504a90cce63a8c6d0a5230da198ce650a4a363a197c62109490cb65e490c31b12148c6c543278aee095218ac327062a148c2928db28657136c5784327862a3b542938db4862b3b7476b85291b6d0c2e31a90db0ca5099e31686528483090413342f5855a0cfc97442a98cbe2caa14ecdb91dbe14947704281a1a20ef2134c38106ee463432a42679baa3bec2948f0684cb09941ba83731b010996739837f1b09090612088611ba1090629285271ded07a62948ea483a30fcc3b5930a83830fcc3b59314832314545cf868e81e32ba40788d9e830318d41a982ad254a3c7a0b6d1391e6a42ba098c0d916b9044e18083051355024e023804d08bd022e39a838880cb229c23588aa800f00dc00340579fae198a011c5c52299001e1348023095e0d241a5829f04ca3f647fb921300ae0a740c085f3000e10ec0578113098a130c25e82a90126104c032808b0381044e011829f00ae001c05782810225001e011829f04ca3f649098057053a17cc0c082670cc616c42d68ff706963fac78a834904d20cf409884c50fda1a248e780930a3e001c209817500ca064499481e91e0904c60118267242604c43cc816d045a2a2c3a2411384ca0bd202bc2651fb23fdc1a58493069212ac0e8802304ca3fdc7ec84930956) (q (ReplayFast.packedGroup 6 0x38c40218e39002a364c09b81111a4e00cc66082c916524a5458b86cb04de381c35a80691cc201bc0518bee80df023406291e7047609cc6274069802a364c0199122808700546c981111a4e38c408f80151b2604dc0198159224647346608bef09a200fe730810d189d00ee5f780d51ebd00565da86091cce00fc5f780c1005e00ec6aa821b16f22ddc7358e6f0d72471c69384cf189e01bc66080e3062642e45af85390d8a1b2c35d86b50142027c8f285ed002a088c208841b06aa3ec201fc03b1aaa055c333403b998203948d886c50d761b6c7358033175239bc8e38c4f00ea127409e824d06a20c641b68e46806700cc73380430c12364a019c0431b262ed4021803f189e00cc01d813904da00fc627818b1cdd00fe01f8d5500d2060c7374069807e35540348d2702fa39ba034c03f1aaa010c6c9809d020a06546608125176900fe04080751982039401f8d2700d21b1436d8e6f027a062453f403f998203940218d9300ea02ec03886bf0dbe028409e803f1f361b4a01fc081044e17b409d809d008604140c6834d01ca364c091803100ea02ec01f807900a6191c15981ef1dc61b2c00a8fa10e361bfc1c09014802b12bc21d81d903b63e3400a83b907220f3472b40818086364c24e86bf0d9202e2038c6c900d3010c05c8d9280a7047486740438222349c737817502d635540bb8e47008601a470380531cce04dc25784e480a70bbc6278257095e048425885fd1cae1b6436b86f30d82464c029812703ca39842ac921080d3012c034406b989e10ec22590cb024e3982034c0331629010e73781111a4e05ac6aa80e90086399c08481550da5010e0888d271cde05dc7238175189e00cc09b806901ba010a034c03300d2013458a40699cde05d473081270222349c6278e5700e20f640708cc08087077c0358e0704ee095c4024033806602546aa40338066010c6c981111845010e03480671cd604d45d4403380860bdc0198d2702220202019ce6702aa010c0b38d9301d2010409681f50da60bac57b8e6f1c8e0bb40c58e07189e084410580bb1ce2378c1f480330d45059e07481550da6059a0aac6c71b5e330205cd1b1198101a602180951aaa05546c981111a4e03a40b486d30dba01a45f78e6f02ea05dc6278e4700ea056418d8e3880d339bc0218e5702aa364c04a8d550222349c07481690dae1b040348175189e02e48659185087646e473041698222349c0b3c2eb0a7505560aa8bef018200bc04a8043025235540348e5703ea019c7358167189e072c730847f0876441486586bf0aea085c738416780860dec737818b1c8d05560b38d27008606640aa4167808602546aa8e57025207d4660803123622d7c36582ed0e822ab47038e610422082c86c81cf0752394204ac167012a364a0b3ce6f0306066402182f704d901a603481110086055617b808188ee39ba034ce5700d239bc02182f7081639ac693811f1b2605546aa8081189e062c13640819a4e07d405d808100f24374369843b17521ac40488a4b1ca22cf45f740819a4e03a402281f505961b1466086bb01020ee4865415580860bdc1388e6e80d301a404a8d5480d301a46278d270816010c07480751cde05dc72382eb0da61ac436e91e506360dcc5f7409582d639ba038cb5100d305d473740439c6201c46c98bb5008644547188215043a010c86c81cf1ca20254738806700d22c04703843b090a102c0aa8e5707260e9c8d4415580ce04d67b38e6e812b39c41f383e31cc2436472840439c6201c46c982151bc600cc03380691602381c021821d1ce22fbc04a81351cde06240c1818b1a4e3554627815507ce0fa41f183dd1cc2399c7288e57098609920aac0c103ea019c34a872b03da1aec730840b239210ec23f41359b26047469381891cdd02560388d9317de08546f1803300ce01a45808e07034e08740fa8e47026a313c04a81551a4d0256082806700d22c0404a4155830e39ba09ac0c11c0e010c738806f04ae46bc35f86f1216e0784177855903f2349c2148e6702561c02038c06700d22c04703821500e2059c0a9816902aa313c5f7823b026901c603380691602381c6aa82cd02b233045f780711cde0444693817502ee313c72380b90bf10b360888d27042a378c03380691602381c71c8cc1059a4a54177853b9c8e05dc73744d18222349c0718cc08223182c0978111217e39bc268853a8c1705c4737437382b238e2086c10d23cd0b2e1898cc084cb112c8314125a41a060c6278e4706e6055c0928bee8437048c66042178436085c6f1821d1c6204a403a8cc105961404132444198aa3a7c2208e968c07002c00846018bee1a2218dc31b163117f607482ef020d17e6177884f235d03e614980f88b8331041768c288a9f17d43e986870cdd14862bb857114ed13ce56b8309071113b6840848e89bb124c2a743fd88ce194422e43658e4a404219ac4ed24350bc68b483690c460d2419a419386a60f420a7c14f02760a4c14688cf05e2249c1b2836b05060ff428b80af23ea48140c943fd85260a3446782f1124e0d9426e890707fa0d3c47b44dd86d608bc8ad414f85260a3446782f1124e0d9495b85bd06d617dc14184dd120e053c21e8603123a027448c84890bbe0fcc279876f0eba11bc22244dd85260a3446782f1124e0d941b585f7050623dc1a783fd0a2e) (ReplayFast.packedGroup 6 0x17d428b8ff7250e015418782f10ab2175c1fb85290442008414982f9082619ac013864b0cfa021c057854b1eaa00a43e6819702ae10da043c29f1302016e1a78e22804f008417c8517233e4b7c1a6913d130100860108027256e002428b92df0c9218cc1b585f51e860bc402d8a19142223d432e808680b7145c0138f4300424adc00492df0c9218cc057836b0bea02ac51d8a4712060a4c2ed82250a0a28942eb8729250e1f34925805a8157197c7a1808711f223ec47f84db0f06122447b80bd250e237a043cf43015e172406a8a2f146e0a4c26d87831442399478c928706fe496c23289b2804f145c01080af256e009c0088a31010e28e403f92871445021e010850925bd01fe26d903b0a021db47e387590ef2097415f402780424b7c32486330a2e4adc0088a31148a26d479085350c5e3d0c17887bf1472285c32e8489055a1ed2010c07f004225b400889b5060a0bc4013402180fe0084178808712de28944db80c51431021e04380090a2e3d0c03f8021053e02ac26d8e650ad21e0c0a740ab92d228744d680c5141d021e28b810b00fe00842fa91d10c964b9c0018493094a1354269816f265609042e984470ab901fe005909d142e0d2c0108a2312da115c51c829f12020a141a082d480fb05fc0af40219e7e4a1c010896d002226d41a48305004f044450b4021a50e3cfc010807f0a2e17d40048349020a009c02dca47136e240c8aa8a40804f009c26684db051a283c47c8a2d135a11844164027853e0c3c0138305007a3992013c58d1c5203e4754402180fe17d42eb83f70a52145c055840b08764b042b08369004e040411b8021015a021c03e9245086e11a41d9928707420c3c059815b021206640088a1900b625ba013c51725820da4324807f0bea175c1fb8529004e06bc0d5829f0ad615b42b78f3f1e6e0b642ca928522220454943811d02ae05640c7844f048104762eb83f7081610ec0a1843708d201441d080b30212004450c896f03661d52084c305034a042450b896d02234b5c480410983e629ec31c832a816725644db89b50d8626c203fc5f50bae0fdc294891f0a2e024c2fa92e70c96175c1fb80b300fe124c18181090ab902ce28b91d1069a17d4973864b0bae0fdc29482211e7e124c26e843707663f340038a170022291451f92f50c5a39fc05985e712d90436276919c820b0fdc005810482030404152410b8a2e0b72084cb0f1665024e023804d01261ca427a41059e2e00e479b40fb83623802070c25514ce285c4bf8a750bce077426d855e81ab03ec7d687a9015e035493282210ead035629a85db0aee03ec3c68fad06221ea41f58898818b171c23983f9233902262e3848f229649fa02ac05503ce198a02ac8f100221a4408280e10b9203544e480c513ea079c40a81090bee15041b3904524c60fac04482330c460b04313813b160a275c02a839909de279491a876f0bbe27f43bb83bd0bfe15c4501410992c60a1c06289f50446178428289d71e7e041606a83491391038606a89c9018a3f8c4fa40d5818a27d40708d4b01aa0d3c4db40d581c203144fa8f3f067a035450488f1002212f40848a030c9204142f085df12c604344f2410585261724112810b0c0a1e9c39192b10209042e2e482250a46149c2da9275020a1cca084c2930b92089429a85db020a1ccc3d3852e820b1974391831109d20c8206ac8f1044a03543ea87230ce226da070c011018a27d407089d707de171c239869102121dbc3b88777020a4afc4b1810b0bb6177c50189e50c92043696f887a821727f42d588f082131a4407089d7018a27d41f787a310f627b495b8b4d12c5041623985c7018a27d41f787530eee10741d090510ade2cbc14988f081fb1dbc3ec82e309d5038643d80c513ea197447882250d2200442e4829301c227941f985df08de18143d38fa91e560c42070c8f100220a4c0f385170bea0fdc73489b70a520a7c12f834f1dc103562d089b6818b1a4459d887a817317742e48293044a400c1a081630f4a0ffa059c7270e4a19dc3ba89c481470cf479640a19e7e47e41da409f80ae000c84840958c5e0d1483d4075860a449a038d09100ea0254003834b002213640388879118a060444d40959e5a01d6848807509c602060ae816101aa068a03ac64b00e2124c03a868321220d2c7ec8ff7043d01d632580750cc201c489b80812122222c04f8497061e12bc26380951985027e1a7889a812b42e46944081897a424203ac7430cc501c67f283491e9a01be341866680db1a444a3406b852a3eec85482bb20b501a631a8192808718d41e8403380660ba462c403f96b603f2019c04b009230a42e0803f008600cc60b4043803a01841628567039a30f201fc0491852013463484b109fa31da01dc2a5002900ce3a5810a802b00546c981111a4e00ec733812109a2330473780690962395c73580331aaa054c5938bef008600fa019c0151b260444693803b1cce04842688cc101fa1b1436d86bb00d212c472b84af1cde00cc035851b09ce04fc131806d0166313a035c45900d501a666080151b2600ec73381110b22349a021c0151b2603740888d2709623d9c72b403b9cd600546c981370066448c02180151b2600cc01d8e611cde105c03484c300de313c5a8910480df00546c98033239901a600a8d93008600cc88b8f5e8087)))) (q (q (ReplayFast.packedGroup 6 0x120c049840b087617d43418517003a1f8c15283750fde1fac146835117c64414622401f80ba00647738484803b012c023806124a209da00dc01900ba3fdc2424019803201247fb40198092006c01d804700660174026804b00320184153809b002a0dbc14983250ff2029c0268047169e302200dc04d008e017c00d8019003a007c19d87ef00ea20dc7fb882508d6140477f4075828e251a02fcadf0cc50126062807f00ba012c00c801f008e018403a80490d22158434180a101660a9c04d83b504ee0dbc30f87f710122bbc41140498d224a1c2eb807f00ea017c02e804b00320074023804900c21584341867f093202ac18b8ed31e7e0a9c1a4827706de08dc29483f70186084c07983011c5d01d63488561108a02840598803102201d441f40c580fe1a4402680470cfe0044062846f08e620c40b28826818b00442b088470fe2143c28a8517107220d441887b90c860fcc413823d0bae15c40558840817b400c3d285ba80ff01f4023804d08be01fc4198047009a117c418882f0ac220ac2bb805f00ba018424c804b05862084943880b062e0c14759407f809a012c03086910ac201fc23780bd0586211a03fc56100c201340258845058611ac4129287102201fc40d40bd80be017403084990ac20134025846f05863c042be883b0167174c055c01d00c248fc050c01d003e0d2c56c80a1041e438a03fc2c500be0134023806105f20c34220407d8cda1a4201dc05d00c20934146803a80f7177c9914051a0ea125400184a6806f0f4c777402986020be402a4027804e008424b82f10052175c22b85f50a2e009c028833d00220fdc2058021250e0c3c03e80371272299c999834f202248ac3928553156d00de008803714de25044f9901121023c8201bc4890cba004426d807b1d4e2e144e388ef22223d5c01b862d1e6e27ea03ed2b70ab6137203dc4db09120bf45c28afc80a33cfc014c0210a2e009c028807f067a0044180829f00f600a405592c106d202cc1a0892312723d0c03e89408167004453384db1c5a476c73240ab8042009c028807f067a0044180807b005202cc1b480bd227e02aa05ec8db122637644a740b380a2145c03f833d053e009c008807b0052008417880ab069e390a055d1f901c1014603d92df0c9201447fc80aa80ff008428b802700220c0403f807b005202cc960834d06d2299c52983871e861ccc22a8a6e81670a7c03f8029004e0084178825512fe244c11181dd0826271c1a580fa815f0d2c02a407f80420d3c014802700221014180927880f700a401380210bea4adc32592e7002201ec1c6802723a20d342fa92e7256e00a4010897f14de244c52982230cba0fbc2e784dd09264bec035825480f70c0489f88db1bb201ec4a7407d80fe12fc0b9807c80f714f4249806a8053009c28b80290d1a10c422b90770ad100a6141802900a3145c1b580af03c64d4c8fa402980a2115c28b8027002200842fa84310ad21404033903b09b61db47e387590ef20afc29583b708d211742d8802880cf10bc4c9405188ae145c0498027004217d495b864b25ce124c26e84310ad201ac2808051234a05e4087826b08ce2c1424281ad24ce2a8424b8699017a3aba028c027256e10c422b85690a0213742fa92e7092601ac3258283004202cc902844700a2158c242806724ce2a840f8820500f502f600884a3050a4b6203dc28300f602f424b8bf31c16314c73b823f04a102f6330834b0ab902ce26e85f523a212bc28b8093004e0084059817302de118c588830f092e34b485c8cc68167474428b8027004200a4330873b097e01f2014d137061e125c75640278a2e17d401380292016474495b864b25ce124c26e80030016134c26a84a5126a4cac2e9852902de111c12040a980060cc2014c5170bea02a4059911300524b041b5829f0012009c1258e651cba148c73440b3815200a49608517001205cc12040a9804e12140698517004e00a424280dd0c92422c2ab818f01b24b041b5829f001210ec1988b9d03e6136c0a381c70ad21e0c6054029804e17d4014836b01563fe405440ab815e145c06b40298012009c28b85f5015600a405e84630166090205ec0090a2e3d0c01380c50a2e0a7c0048e650a2e009c14f80bc816705cc197919e8157002428b8f43004e17d421d85b10b7e100c89b80ab0262112414f80b3018b2e740f981c709b63c1a059c0b3017b481428f40b3861e398c7148c4917d2102428091048157145c00480ab048205cc06b40ab8012145c881919e80531f341fe4027804e192c0049102804f008401385f50bae0fdc29482210a2e3f0c8cf92df069a02ac014927701660d14943895a816749dc1808293070e1cdc39a86fb0eea2bb424f81b51e6e25ea055c517233e0d3496f85f51f86009c01085d707ee14a41109287005223344648b370e4a04143ba840080534c4c20a828d0bc20c0411083a5070e095439b8f930eee15fc12c846903ae426c30340278a2e00842fa80b31f864b7c0898027122a23740f780ac804f172428b80b325be044c8cf834d0bea3f0c01485d707ee14a41108021250e01541a282f90156009c1c382a10e6d02ce014864912a20a4c05580ada50e0152055c02105f20bc412a8087869e44f2014c3f70a2e00842ac82f1250e0154014891505f20cfc1ad88dd256e152c00483ce8053) (q (ReplayFast.packedGroup 6 0xca05dc5a5077502de32f83de81330d9c06840198132385c04c8d3905da3a1a00bc017098a3b3c00b8ec901f600642658ec08033005c76480191a6a12c405d4017802e3b3a055c3e52361005e00b8cd3003234d485c8b5f095e0bfc0554017816e005c76380191a6a334c071811b00821aa41ec8ec1098641fc10040b7802e3b1c0648dad002e3b1c05b80bf221a05d46304017802e057409b80191a6a2d946694017802e12bc05dccd3003242e469a40179d9e005c06e80f4802f476c66980191a6a2d7c73e801701820bb406f8ed11c2602ec3c540c180c2005a05dce7d1b5a02ec66980191a6a010410480e501f23afc1ee80c081cb39f466980191a6a01041f1820901f103061328ec08177032405d8ec718c2114406380c1017638e45ff8c61097e2da4212842d04c102f614b8293017902ae8ed8e7c80333b3c00c817115a200642628171015500666d681010032061c56840198d72356c09981051b5a31843778ec119a6048c072810909ee3af41be8e3900323b1c8c286bf0d9203fc1628fe882132b9475e818915a103ee07d8dac820b36b426381019d9203ee2928ecc81f336b473e812900621a8c36386950da204cc69a80e3087234d46d68e7d02520be408340f78baa0ecc7ac85931e2d03ce29a853307ba03cc3cb858881e714dc29a83dd0785038628a8efa801f0fb42ef85c70ea61d743bb878708424094007807a81b30a7c06d820d16b1035e2ed914c81ab18bc1a9830515cd034e1a9822506824c0a062c07b01871e9432e83f30b4d02f653286a280eb177c2dc4049809231ac2938c3480d70d242f583691e59012e025809480a30d2403a9044806f4cac2ca9066800b02f4002840b018a235c23e80370c924ae444e806b1dee136c061805114c101ae00280bd0816031446b847d006e192495c806a806f095401b801114d2297c80d87951dde15bc290906320a100de12a803714ce283c18085771d3e3edc780403784aa136c77b803700120efc52e40c5804e02f40618da11129030e44e889b0f06224a05ec005256e027c44d4005800a02f495b889a817b001405e8517113502f60028a5d000a299c061877b1f5240ec05e40c3800a004426d846b0a56140405ec05114dd0016028800514e224540618a6920761dbc44e87770a2e0abc52f400580a2001400580d30f0626fc95b886e800b0014062867b017a242c3c1890d0e9e215205ed2b710a9001616283050c5e19b41268293068a2bbc05e80d5165e1ea43d387b10e221dd437b87392442194c0278b1b071e0e1c30b84df09c2067404a82d106c606ec002872c81ab031433d85f70ade15dc12a81b914c64adc28380cc817b2bbc1a28293060a18bc16280c508e6171c33d85f7049a136c790923b0f8a1f1c12a86fb0eee02f434e93210c0e14c42d1856f0b0a161c0cd82470372495c1d58a59061e112c22c8c5081a729bc00589c0818b102c06280d301ae1a341b580d501b205c437c88d708fa0c3c11640d98ed20954287840b01b2235c52e87d114dd036612a840b08e615dc23e8f051b9e3edc36a40d780a21be47ec80d901a6031433186670b860cf444b863901e6038406b890c81e718b44d389bd138e23842ef83010afa0a4c8a640e181c223d42198a1681c3122432e853315d61c34461885481b3034c062854f0df23f642578667067a036432e848920761e0c3b6857b111503664868a6b1382035e204854914dd034e0698a5f113a035628b868c81a710ec0288a5f14e2031425787b904aa192483991ff0a35031633380c520721a2c95b834b019b01c407b84dc818b283c53480510df22984187850106023ac2061d2b7113902f62e38777077a0c9c93f4051881601442838b3b092a129c035c0091135014640985b11b422cec89b8051061e11f446b888b092e3a7a015c02b12ee260426d80bd1306030c4ad862f00d5030e53e80bd817a2cec43540bd818602f443540c3930200ac4bb80c312b63c843de8f1b0c72260c1f08672817b260401589770186256c79088cd0f8a1ddc01380bd12fd030e4bc802b12ee260494389730f0625fa015c97f001600ac26c9090805700ac4c188cd12fe256c4c08aef12f60d14182862f05261724325923b04aa17bc0dc856f009e1f143e487770e724cec1c3928d12e901ae5bd8964805700ac4bf89810cda0d843ec877725064cdc4bd402b92fe00ac4c0806b0fb22eb2035c493130215dc25790070cee1ddc2f1913b234225cc2a38f3f12f6001c820402b92ea26044bf84af04aa4a3c32683fb0be20f2c7dd856f04222eb43ec87772276124c4b98b3322ca175c1fb8ae3005601ac2a6807125a102f614985c900f625d205cc77701f902ce0668054815704bc89140a78bba02f2050c62d0c6a0d4c19f82ad060a114c0c0922b06be453c04d812b0e621ef40de8387091e031c2c186a481370ab41a9833f1d1a2bca04bc1b515d9024e81d90491e41006600c84fa80ff006408b40758032189a030c0191501017e00c8b1480bb00640a6404d80322c12016c0190059012e85c8578809314942918c32808f011c04b84c8808f0b1c67e4033911a00cc442803b8a22027a019cda1110e12bc31c84db0f06002444084c111122bc41d084ac803f1714355401d8bae02e200dc0710431006600c86910035006600f801b003201740238061090a) (ReplayFast.packedGroup 6 0x123a03bc2c5061e0c1402480231422284c01c8a0b0a02024c7568513141d01b60308aef142e0d141e088c280c34cdc7f280611fca0b1403680e5150501b67f281fd011601dc04185331e5a0cf47948049058a0064182802300da212459881bf0b9a18943c482250ade1c4c37d8249144e0bcc20c85d90ad646b46b88deb0342067c580408b80920b1400c8f290106022c03b8a48811714cc18286370ae6412c89380b70f8a249c24490070b9624f482b83a107b5020e7f284aa80db18cc18286250f121c541d087c90c2a0cba030c2c505cd013631c848905010126011814700d9000e25e80030ccd010e5a084dc801b036c00640378092020a011d1dd006e010c02680371e2a1e648ee8305058a008c8fc84bd0092020c7fc803922dd012612781e91b3d003614f85f7049a19240dc858b00c200343c28049010611cc12782fb17e5020e6cd84f11d39008e026828323ba0c1431782c500460d14577809d24ee225c02e834900323cfc73b85011149008e0d98235004618ec42940238afa099c05980230f8a0e842ef877710b22cbc303885708d2175c7da406f8c6e035a026c03723ba01343338fd9002a010c25e829300dd01368ee8037060a010c001804d00de0d141498aef1c4202741a49277112d01be0d983050c5e0b1411a88530afa18ec24f80b30f7e0e842529069090e006432e8af8809b00dc8ee804300060c1416285d315c247e419e804d052621543ef87e110a60e6c2a987250e6a1d443d492891ff60e242ce85a30b52066c037885700723c5c9a4885880df0a6423985ff057a161405e404d9c5638a429285231b02389c25683b30739010e431888b068a010c2e98ae10aa60d9444d40438556218c1a28305117206fc8938625117e1c342f786490d3e3d4c6f290110692226a01bcfe5009a00b60168453006e3f9403785d3008501be18282c5112e06fc187837116ae379c6cb91eb03a9010e01b802d08a60d147f2830510fe2d5c2a9808a806f00b42298fe510a900b602180371e5a0d245ab802c806f00dc021c04315c2013644f8077111d010e43388bd10923f9444f40378c6a0e0c1be819d060a18bc85787d70e221dd478f848f09be15bc10380370d3206d4168901905ae0ac49a68ae10fd100de31a837d215e1f5c3ba8f1f09b23c843ec90071e5a010c1a4889710aa224c82e8f30805b0c1431a80a300b50066050811d01aa3f941a4806f061e10242f983490466199433d867f006e040c78a829f24c64114117814b02923ccc0168f3f02223fe423a81f7009a14a404181eb001a48e40d4801922220274082842b16fd020e56f83c9013100de1a486650cfe19ec11981d3061e17cc0cc91eb01b604049319045045e04240a58149010618a413c8911241a2c9c0a1804d005a3c8c01b839e8203102418784270ad2388c1aa888681ab3f94204830f069239e47e58345084e250411a8943020223ea050c0a101aa047c1a182ad081228ec312917d2021047e05080d524562bbc1a78a3881ab028456288b3060a4b5c4ca80d522721c943ba8f2115664adc0b68ac681ab0d3c04e40a1846a250c08f89450ffa1fec050857d01a9047e4a09223084e217495b802712662784495411d94e227045358a6f15de243206bc57701ad046e22d809d0942286200ec2df003a0d6208bc35310dd01a6428806910a90456316862f13f5016e78e8672802f2194149800b00aa005c44e888d09ae021a00bc01710ca002c02a83450526016c45484730692017445a85011c6a044614f8f151ff23fa41b387990025005e432800b00aa0d1402d88a9118e1a4416f8111002d016e43285d71fee1a4402d8115111a07ec78a8799053e09048b783f70aa208e444e834f05390456943829300aa3cfc25e833115960e8c716405ba50e045443282931fee45dc79f8349113a015444683a3061e016a08acf1510ca0a4c02a8fe9022a2b8444e888d0746021a08ac86500aa0d1445d8f9d037e22341d186a11bca04461a4889c821f177c97c410b800a00aa084c5f7087904160a2888a8207040c739837706fa3882080c62d0c76294207fcb570bee02c207ecf3f137503ee32d850107de21e443b88510bba03f41128aba81f311ac76140f580f63f4499d40e5922e272c53c83c7200e1f1490f8a1a80eb171c1f6807481c71bec8038533044a0d0c79882a3204e09242fd840f2635037e239892e813b28fc010c09d01be290c0718a1f0bae008451685150a0e4a1c3358349019900860718a1f0bae290406f8a43095e136c004866b067a4a1c11a89b1061e0a4c1828e2901a23a94010916f0a4e3a6a071ca41013a037c52188890a1e145451a87831459027606f8a4301c60084514846f12d6178411a92f90f4a1bf414f8889148203945099223039213fc1a089b1013a075c1a5837881cb037c2f98a4281c7222406f8a4314824ae495b8649145a002426d8a41147a16342bb8f0a81bf08d400580df14260b7c00e8a1e81bf19b44d88349046a0d1406ec691002d034618292591e41008e2be8022816744bc82b401b803613e2042c231010a09d413e40a59e7e0ed2023c0b30901006602380a50a4e0062064c8e313aa199c1a489bb24ee26a2060c3b30baa3f3c88a84368093012419940bfa35a019a01cc3f71e2e3cdc01c85f101ed019e1e6856c806707cc03340218042))) (q (q (ReplayFast.packedGroup 6 0x17741128163014e0b7c875914122ae48a40398581070e1adc1c5404386920d5c1a9834b134e003408d403f807e19b4021834101b9010e14985dd0cda027422d8bab0fb21ddc00589c3264219a44e9403f8bba0cf41a5809d08b64c341a489c2806f027401ac2f9010d00ce0138021002100c6324907300224ae414f8113015100ae3488f0e801b012401185f3060a003402482c5004600c448980330a2a4adc015829f050a0c3c71640338092008c013800d006229741628a671e421f143df87bd200e3ea43a48033167629ba019c2bf20762ac41db8a5304aa495c2f786490ade15b401a8b22806301240118027060a003431782c5006224240198235006e0e5c48590551e4209543e285ef0c920ef401f8906808300d40334037804e24242378515256e00ac14f828d1cba02d471640338092008c013800d0062242423785df060a15f494189e10c9e1ea448583a10eea013c26c8042806301240118027060a0034317834505261724577806f04aa00cc0188a6314b23c848a5807a8063008c024800d060a0d1431782930b9201bc12a80330c9217bc16281b90062162c02f40338c9217bc14992b7233600ac1a6879e80630124006862f05260c142e4806f04aa17bc1628649037215bc0118027001200c452b84db0096016a018c62f05260c142e485df2486453431c8a0e8043000c020400d806208940248023060a4b5c022800d256e466c1a68b3725fe1c9414983d512d90036011804900620c1496b80450c9217bc01382250cbe003426c84db1676477401092b900660a0c8b7913f105a00dc06c80db0b66493c51640338046012402286490cbe00c41128027060a4b5c00684db16764774010836b0c0217bc1a18f0d00660a4c02680f10a4a254c59f834f00c101360cc8953069e28c2019c4d91c421984042807e80430a7c4c98033132226242e48b6b0bbe49a403d400d858a0c3c1628023009200c418292d7008a19242f78027001a445c8888483054e41fc010836b0c023c340478103039a198412d80f120be149c0a081510aaa0712010c049222e008c01384830012192416289931676265c12d809320be05044c3400d80460124018830525ae0ab432f862f17022cec006829f1c5215a40268422801b012401182c500620c1459d8b81008a19242f7836b1d0a0d3c030829315de008471481b90b160032030c2ad0cbe18bc51c804d1461016e7318feb1d49012e02590c51fd6120c196404b9c52093c8b78e9a808b0114182803106860894156862f00960a4c2e4927700de28bc79080d10f8a1efc0cc86fb0e46491c191808d0276056a025c045009618dc31c8abc8097011402480230062009c112865f00963c842478abd154a15bc2b98b3b0a6a179455b8ab520a23c5c1d085bd089a140413f404b808a0c1401880490046009c1a18225055a18bc3df87bd0e461c3c3a4901106460b4c5af813b075e28c426d8fdf09762b241df8aa8808b0c1401892d70046012495b92eb0a2a009c02084d9000626844c789970c6e449c28e899d01ee261a020c0431f16159201fcf37067202fa018c049006218ec31c92cf24462402018c031060a18bc911810d0d5e480490492c9233a0a24145856f036a048c3928699046a20042c182a901ce1aa2018c33f060a0ab402480230c5e012c78f87c50f7e1ef43e387c90e461c3c3a4869d0e720b4c168805b00c2020c30c80e70912122c04a803f006212ec0208b5f069e022a018c3b9006100fe296838f0a6207fc238846b0536140c397870a80630114018875d0ea60cfc156865f0246067490c86a90d8a1b2c36781bd036e1a4c397803f07ea08ac19180ab21de01b4235843f0ba21e1a036c52b088a140c2cb841e80b70cfc31782ad060a012c78f87bf0e1e0b440da82d30f8e1a743de87490f8a1ddc0248023004e0b14036805b095e002403b8235258a418c04180e70912122c04484bb008a022c04a846f0a620df43034095804e2cec495408b855a0c14317833f1e3e1efc38782d300621f2439c8723063e2cdc1c491b1045608a4959408989660c3c74a408385ea12dc1a78b5e80ef012401182ad0cbe0b142a1827b09122cec00c405b8092008c0138077046a4a0c001805a80ef01b40248023004e01dc4948f37011216f203bc515013d01b62b7857d0d3208d2025c3050092008c31782c509b6018402587150f92123c948856f0afa08d434c91ad24f624dc95b88d88097008c02484db00c2137c27084d9004e0cfc18282ad0c5e0b4c16880312172012c24787c50f7e1d743bb872300b611bc99d85df0c0e16742cc859b03fe0a6419180b7088603bc8f0406192724adc46d405ba12224a2025c1b509b6137c270856f04061a6411a857d00b6012c39a87190a324b3a02dc34f259d012e1c48387033a200435240498c5e018431a830500920ab419f845306a6026c1af914f0b3e06d438687310f7a0b4c1c3848f01ce031c103856f24321a64365870702da0a6c3e58234809301247f280610c5e23d45bd84d921220e5a024cfe500c20c14024862f00da016c0258a11141a284c1f985e906c20c2c3ec856f0ea63c5c8288a0b074214042e7907c809718bc155835716f61e0426d87d70e221c64025405b80da0d1403083050c6a18bc03b82ab06ae2dec3c0805b0fae0a4414787110e321dd404a851902f6) (ReplayFast.packedGroup 6 0x2d2c4a84037881a240a01ac00d00220a4c01a803714ed00d60068011052606cc1628533006a122432e8a5f021e1ea42068a18808f14cc14982c5006b089441680c500b100be0068011058a0d2479f8925029e2a74546847d068a06fc7198f9d1bdd003e01c800d0022000400a80090366122481d850108e6094c3b7874d033606743bb802f00b64afc013800f00d6042a007c1b308e61ddc95f875d0a020fbc32e833f006a003c2ef8069017500d655580e3126100260068011095e2b84004903b07de14042e384730ede1e6c3a986fb0eee17842ef805b083a042c01383a1067e0914498400995c200340088009058a011c0208925029e295401a8a24808f003400bc027002d01061d98f37018203dc1978118807300e43018054807300e4000804109b600542578047207614043b687731f8e1dd47d187790a5a06640278051069223bc4e39011136901468fc8115214226d2027c34b15b22c1c88b8394808f010426d8015091227541a58ad91e5a2a6c299862d114e427452992cb1445010626d8015095e1e0c0a7800b13b203240048041069a1a0c732829f1e2a3fe41b5879900c1010600588710016238c2e480270bd6123423e89cd1376043c5cb8225018500e6943804701ee3f6401c86910c9217bc19c84af0081011e9438001002a01444ff80ad13f6136c03187a90eb21dd415f83b720be011c029804e80c708d414981b300f6277c013887680a700a404e4051a50e175c2058001002a0144056863909b626944f08af10f8a1ef41d087770e920afc1eb839300a60f0c3a386ed23c5014e316801f247611a47da88e480a34a1c02a9287000200540288fe50b5e272a028d28711de4a1c028802710f101462e684890a66136c31692870bae19744f183f3103e28042f780530f9e25844da92cb00a2271a029c4db0c721d943e28435096900560028053002a175c943801913e223a405689f3052618e426d89a513c215f457887c513ba0e843bb83b11f6900669438066802b014c0028015058a006202fc6fb0eee409c2d19320802b0054029800500be27c447489d100aa27cc14989a50afa1f143bb8b2e80bf12bc301834b000a19ac00585c31586017c7e69103095a0b9417083a115920bdc1e2405f86962ce200ac01500be12bc00286f900aa27cc187840909b60024755405f858a00140298018802b014c00286f913ee00145638a97128a0b140df8acd08e60a4c00a8ff91f3a37e2029c05300be018c002894300220a4c01a8a3a80c7017c2e9913700a9017e00680530ba6001489b88e913e649dc4d7405380be2b84006800515b22702000c0530001017e0028ae114e1014e2e9807d0cc500063368a7d00c6015426d80010f5e017a000c06300aa136c31f8fe700da2dec037848900023fd43b8805280df136c31f806d16f600144d7406d8c2218b411a89c306a608943398f3508f50006257835900c63f9c02a931300021d9c029c06d0ce9000624484db0c7e0afc25b84b900da19cc33a87d90fae1f7434e90070df61dd439c8a150caa13cc029830700de14c4065800080df3cf4339406d86a6269a000c3dd0122000408386d71f1a21343fa92f71019000600080e903a211e2029c309060e0f7432d819d04d20dec1c286730fae01b436b810700a603ac0e080f30f6d01b67c6884d005e090c3fa406988de111422180f505b5018e31f865b000a0b14034833f055a0d4c97986730faa1c8c248823500c6122405040698cda01a47f28489001a29dc2858a1880d30b14033c00500310196458800d10e9018618a91770481017e01f823480bb003449d404b937a003452f4023937e00345344005800a051c4a380230d2100f64e5800d150900b6560800d13dd008e59d8004803b00f400681128037276c0068aa68027037c48c846f12450016002801b00be017400988730fce1f94428886f10f208941a0865f0bbe11bc14992f90b921e9c3d887230dee4c1439c9085063a491c1f683f107ea0e2c15b82b5255e292a009c01d000a006c1a586f9250e4d0c23e8065002641fc88f4013a6621a0c18a91db00250076796834b0096006c796834b003a01740028e190faa1c8c011885110de034c842887102760cd2011c00d10ca44e444e401d915e22b40168872800b0074002834b00b6008c437834f10d901360068a18803b0d24002c01d1e7e29f456c805d00360194058839b009a0014448404d8cbe0d3c112888b013a223444180751101007600e91f90036017402f804d10e621dc283887510f2278402a405f801a016e00b8010809721f400688c6803b4cc41a4801d069a2d5c07f92ec803b0d2420385b70b7e16c41a6801b16ae1b940588ff11eba4904067401b9b42115c00d801d08ae0174005889a803b115c00e804b0016218a025c01d08ae012c428401d9b42115c79d804b00b60074005887c80b7115c1a088c50e0a222a025c04b00930034008401b8092006a025c457001a005a024c45700ba012c024804d822e21f2024c00d0091012e0258f2d067a04ec79d805d001a013449d8957122a18fc8389042809b003422b88c7001a3cec22b805d113a003400e8010809729f402a845700ba012c03488f2809729f402a813b08ae017443e90af0faa1c8c842886e80930d7446340438692010c01f8293223a046c149911d015d0116149911d0b92)) (q (ReplayFast.packedGroup 5 0x12447740018012000c0008005124500060048001000e000c288802700220034477834b092647e41ed932b0a8900160048001000e000c002894100261404005847d01c1002e004800310c500260008021000d0006001800112720024000800300b9002600588e6800f29f400480070006003c00a85a11205005600180070012003c02a833f055a0d4c00087d70faa1c4438c872320862cdc2d1890300520ca41d6850d217201e416782d30db218c40e1400f801a03b446f400980063f9448a800d14fa2382003c00314fa23cc00689568007000c53e8001001e000c0168f2d0926002400384a68013002402485af00a9002653e80088007000400a80170926192c00192870016180c89b8ad90a7e29d41ed8a170b860e84995905f06020d1a001c001002a005c00c80030bae3cfc1a4801f0036027a001c0030a22009c01d830f003e43e42c7829f003a38b2001c00500460d2419b909109b2000c008888b0b1e003431d89d513c614744f94023803e00860019090803f004400689c68037192c002851500e219fc2a64019802a000400b80051e4e015c28a80cc802f005c011806b00c9005e943800b0696299c15c8a73009d00560008015002e01949438ad9009e41fc1ca40178682089401380170036007c00182930b92008402080250a660314002801913cd00964f4800d1571008600f85c9004e006c2ef8293044a197c2de847d07da0abc23687a706222db47f5846116f9007e008800d13d5005e002928700160d2c2de847d156a2a9428080f8802b0c64249864b002a4a1c1a5913715b2129c1ed85ad2656029427180170a2a06140c891a50936057200bc005004a020200ac319000a005c0668017002a003404f8878802f005400692b7003a44fc4da92b7053e1454013864b0926000c01084d5233605bc19840158c96124c008800300b6145401984d5233605bc018400f8cda29f400780010cda3f94002869100223fdc7ec800d019227ac4f989c70a02034c07d802b0a26278a007c00100163f9c2ee8005002a003c4e089bf0526005c1f793210a0202e200bcfe7137603f400384a90766010a007c00f06820d4c022803e801f08942ee83412006029c37a856f001d00562ee8345002a08948018353014e48a437a856f001e00fa00acfe708b60132007c0970d3100267f2803c800300e4000801500124cdc007903b0ede00344ab801115aa0d14149805e801f000401c8009001a3ca455140098002005401c800d0022003c00b800d002200240d982c5005e007c237804b1556011c498401f801a00440d984890cba00d411a893107e6177c01b875b0f52110c00f933b076e) (ReplayFast.packedGroup 0 0x494380090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25259 : (runProg 6 (evenMask 217) (s25259,get4 s25259 0) p25259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u106 Z2978 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25259 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4175 u86 86) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z5408 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6854,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2881 u64 64),Z7568,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4954 u15 15) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R (R Z5581 u120 120) u124 124),Z1181,Z1181⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7042 u74 74),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3246,Z7698,Z3246,Z3246⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5098 u86 86) u91 91) u120 120),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1401 32),Z6078,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2350 48),Z7196,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3539,(R Z7840 u47 47),Z3539,Z3539⟩⟩,⟨⟨Z746,(R Z5232 u124 124),Z746,Z746⟩,⟨(R u32 Z1618 32),Z6513,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2679,Z7423,Z2679,Z2679⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5449 u91 91),Z1023,Z1023⟩,⟨Z1948,Z6906,Z1948,Z1948⟩,⟨(R u121 Z2937 121),Z7633,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4991 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5702 u120 120) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z7079 u47 47) u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7721,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),(R Z5133 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,(R Z6162 u74 74),Z1471,Z1471⟩,⟨(R Z2452 u112 112),Z7233,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3589⟩,⟨⟨(R u78 Z786 78),(R Z5303 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1712,Z6666,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R Z7441 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3814⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4684 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z5496 u91 91) u124 124),Z1093,Z1093⟩,⟨Z1984,(R Z6970 u64 64),Z1984,Z1984⟩,⟨(R u57 Z3012 57),(R Z7656 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5048 u15 15) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5815 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R (R Z7117 u64 64) u74 74),Z2219,Z2219⟩,⟨Z3386,(R Z7753 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z5168 u86 86) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1502 32),Z6306,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7280 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨Z885,Z5332,Z885,Z885⟩,⟨Z1787,(R Z6746 u74 74),Z1787,Z1787⟩,⟨(R (R u117 Z2752 117) u125 125),Z7462,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4916 u15 15) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,Z5551,Z1158,Z1158⟩,⟨Z2026,(R Z7000 u64 64),Z2026,Z2026⟩,⟨(R u126 Z3199 126),(R Z7677 u64 64),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z5074 u86 86),Z387,Z387⟩,⟨(R (R Z1337 u74 74) u122 122),Z5970,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u48 Z2261 48),(R (R Z7162 u64 64) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3446,(R (R Z7791 u47 47) u110 110),Z3446,Z3446⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z5204 u120 120),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1571,Z6402,Z1571,Z1571⟩,⟨Z2639,Z7386,Z2639,Z2639⟩,Z3716⟩,⟨⟨Z940,Z5368,Z940,Z940⟩,⟨(R u4 Z1833 4),Z6818,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),Z7506,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4051 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4268,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z5416 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R Z6873 u64 64),Z1919,Z1919⟩,⟨(R Z2885 u64 64),Z7582,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4960 u15 15) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1187 32),Z5655,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2095 57),(R Z7053 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3259 u125 125),(R Z7702 u47 47),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5104 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1413 32),(R Z6098 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2440,Z7203,Z2440,Z2440⟩,⟨Z3550,(R Z7844 u110 110),Z3550,Z3550⟩⟩,⟨⟨Z750,Z5259,Z750,Z750⟩,⟨(R (R u32 Z1629 32) u64 64),Z6546,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2689,Z7428,Z2689,Z2689⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R Z5458 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1962,(R Z6916 u64 64),Z1962,Z1962⟩,⟨(R u121 Z2944 121),Z7638,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z315,(R (R Z4999 u15 15) u124 124),Z315,Z315⟩,⟨Z1235,(R Z5728 u120 120),Z1235,Z1235⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7087 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3355,Z7725,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),(R Z5139 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,(R Z6218 u110 110),Z1475,Z1475⟩,⟨(R u48 Z2472 48),Z7239,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3595⟩,⟨⟨(R u65 Z840 65),(R Z5315 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),(R Z6702 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),Z7447,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4709 u120 120) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5502 u91 91),Z1101,Z1101⟩,⟨Z2007,Z6977,Z2007,Z2007⟩,⟨(R u121 Z3036 121),Z7660,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5057 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5828 u120 120),Z1300,Z1300⟩,⟨Z2223,(R (R Z7125 u47 47) u74 74),Z2223,Z2223⟩,⟨Z3415,(R Z7762 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5179 u86 86) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6326,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2582,(R Z7290 u47 47),Z2582,Z2582⟩,Z3647⟩,⟨⟨Z894,(R Z5337 u124 124),Z894,Z894⟩,⟨Z1803,Z6758,Z1803,Z1803⟩,⟨(R u53 Z2757 53),(R Z7475 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4922 u15 15) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,(R Z5556 u124 124),Z1164,Z1164⟩,⟨Z2030,(R Z7021 u64 64),Z2030,Z2030⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7682 u47 47) u110 110),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5080 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z5986,Z1346,Z1346⟩,⟨Z2304,(R (R (R Z7171 u47 47) u64 64) u74 74),Z2304,Z2304⟩,⟨Z3493,(R Z7796 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z734,(R Z5213 u91 91),Z734,Z734⟩,⟨Z1595,Z6442,Z1595,Z1595⟩,⟨Z2660,Z7400,Z2660,Z2660⟩,Z3733⟩,⟨⟨Z956,Z5384,Z956,Z956⟩,⟨(R u4 Z1838 4),Z6824,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z7516,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4067 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4300 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z5423 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,(R Z6883 u64 64),Z1933,Z1933⟩,⟨(R u57 Z2918 57),Z7595,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4967 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1196 32),(R Z5677 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2102 57),(R Z7068 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7710,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5110 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6118 u74 74),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2444,Z7213,Z2444,Z2444⟩,⟨Z3566,(R (R Z7851 u64 64) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z754,Z5277,Z754,Z754⟩,⟨Z1659,Z6630,Z1659,Z1659⟩,⟨(R (R Z2716 u100 100) u124 124),Z7432,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4544 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5477 u91 91) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1971 u110 110),Z6937,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2955 57),(R Z7642 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z328,(R (R Z5026 u15 15) u124 124),Z328,Z328⟩,⟨(R u57 Z1245 57),(R (R Z5747 u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R Z7109 u74 74),Z2198,Z2198⟩,⟨Z3373,(R (R Z7729 u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5145 u86 86) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z6266,Z1485,Z1485⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z7247 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3614⟩,⟨⟨(R u65 Z851 65),(R Z5321 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z6719,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2740 117),Z7454,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4905 u15 15) u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,Z5527,Z1135,Z1135⟩,⟨Z2012,Z6986,Z2012,Z2012⟩,⟨(R Z3073 u64 64),(R Z7666 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5062 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R (R Z5857 u120 120) u124 124),Z1310,Z1310⟩,⟨Z2234,(R Z7135 u74 74),Z2234,Z2234⟩,⟨Z3422,(R Z7768 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z651,(R (R Z5184 u86 86) u124 124),Z651,Z651⟩,⟨(R u32 Z1555 32),Z6342,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2607 u122 122),Z7332,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3674⟩,⟨⟨Z914,Z5355,Z914,Z914⟩,⟨(R Z1815 u100 100),Z6782,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u62 62),(R Z7480 u47 47),(R Z2779 u62 62),(R Z2779 u62 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4940 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R Z5563 u124 124),Z1169,Z1169⟩,⟨(R u48 Z2039 48),Z7025,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3233 u64 64),(R Z7687 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5085 u86 86) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z6018 u47 47),Z1363,Z1363⟩,⟨Z2320,Z7182,Z2320,Z2320⟩,⟨Z3501,(R Z7822 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z738,(R Z5221 u91 91),Z738,Z738⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6478 u110 110),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2667,(R Z7407 u110 110),Z2667,Z2667⟩,Z3739⟩,⟨⟨(R Z968 u91 91),Z5391,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1883 53),Z6833,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2844 117),(R Z7530 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4112 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4328 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z6902,Z1942,Z1942⟩,⟨(R u57 Z2926 57),(R Z7602 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4974 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1202 32),Z5693,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7073 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3333,Z7716,Z3333,Z3333⟩⟩,⟨⟨Z546,(R Z5127 u86 86),Z546,Z546⟩,⟨Z1447,(R Z6142 u74 74),Z1447,Z1447⟩,⟨(R Z2448 u112 112),Z7227,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3575⟩,⟨⟨Z758,(R Z5289 u124 124),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z7437,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4640 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R (R Z5484 u91 91) u120 120),Z1079,Z1079⟩,⟨(R Z1976 u110 110),(R Z6945 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3002 57),(R Z7651 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5043 u15 15) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5804 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R Z7113 u74 74),Z2213,Z2213⟩,⟨Z3380,Z7735,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5161 u86 86) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1498 u125 125),Z6294,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7261 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3619⟩,⟨⟨Z873,(R Z5326 u91 91),Z873,Z873⟩,⟨Z1770,(R Z6734 u74 74),Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R Z7458 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4910 u15 15) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,Z5536,Z1151,Z1151⟩,⟨Z2021,(R Z6991 u64 64),Z2021,Z2021⟩,⟨(R Z3078 u64 64),Z7673,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5068 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5954,Z1316,Z1316⟩,⟨Z2242,(R Z7146 u74 74),Z2242,Z2242⟩,⟨Z3428,(R Z7784 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z692 78),(R Z5193 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1562 32),Z6362,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,Z7356,Z2613,Z2613⟩,Z3682⟩,⟨⟨Z922,Z5362,Z922,Z922⟩,⟨(R u4 Z1825 4),(R Z6792 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,(R (R Z7485 u64 64) u110 110),Z2806,Z2806⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4948 u15 15) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z5576,Z1177,Z1177⟩,⟨Z2053,(R (R Z7031 u47 47) u110 110),Z2053,Z2053⟩,⟨Z3242,(R Z7694 u47 47),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5093 u86 86) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1395 32),Z6042,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7190,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,Z7835,Z3530,Z3530⟩⟩,⟨⟨Z742,Z5227,Z742,Z742⟩,⟨(R u32 Z1611 32),(R Z6491 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2672,Z7412,Z2672,Z2672⟩,Z3758⟩,⟨⟨(R u4 Z976 4),Z5403,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z6838 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),(R Z7556 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4148 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4176 u86 86) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z5409 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z6862 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2882,Z7572,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4955 u15 15) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5583 u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7047 u74 74),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3247,Z7699,Z3247,Z3247⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5099 u86 86) u91 91) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1406 32),(R Z6086 u110 110),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),(R Z7199 u47 47),(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,⟨Z3540,(R (R Z7841 u47 47) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z747,Z5234,Z747,Z747⟩,⟨(R u32 Z1620 32),(R Z6518 u110 110),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2680,Z7424,Z2680,Z2680⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4492,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z5450 u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,Z6910,Z1951,Z1951⟩,⟨(R u121 Z2938 121),Z7634,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,(R Z4993 u15 15),Z304,Z304⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5706 u124 124),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z7080 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3351,(R Z7722 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5134 u86 86) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,Z6174,Z1472,Z1472⟩,⟨(R u48 Z2465 48),(R Z7234 u110 110),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3591⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5304 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1724,(R Z6677 u47 47),Z1724,Z1724⟩,⟨(R u53 Z2729 53),Z7442,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4695 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R Z5498 u91 91),Z1097,Z1097⟩,⟨(R Z1998 u47 47),Z6971,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7657 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R Z5824 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,(R Z7119 u74 74),Z2220,Z2220⟩,⟨Z3388,(R Z7755 u110 110),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z5169 u86 86) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1505,Z6310,Z1505,Z1505⟩,⟨Z2560,Z7281,Z2560,Z2560⟩,Z3641⟩,⟨⟨Z887,Z5334,Z887,Z887⟩,⟨Z1788,Z6750,Z1788,Z1788⟩,⟨Z2753,Z7466,Z2753,Z2753⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,Z5553,Z1160,Z1160⟩,⟨Z2027,Z7003,Z2027,Z2027⟩,⟨(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),(R Z7678 u110 110),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5076 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5974,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u106 Z2272 106),(R (R (R Z7167 u47 47) u74 74) u110 110),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3488,(R (R Z7793 u64 64) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z5205 u124 124),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R Z1579 u15 15),Z6422,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2645,(R Z7387 u64 64),Z2645,Z2645⟩,Z3719⟩,⟨⟨Z941,(R Z5369 u120 120),Z941,Z941⟩,⟨(R u4 Z1834 4),Z6820,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R Z7511 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4272,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z5419 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z6874 u110 110),Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z7584 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z225,(R (R (R Z4962 u15 15) u91 91) u120 120),Z225,Z225⟩,⟨(R u32 Z1190 32),Z5657,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2097 57),(R Z7057 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3260 u125 125),Z7703,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z517,(R Z5106 u86 86),Z517,Z517⟩,⟨Z1418,(R Z6102 u74 74),Z1418,Z1418⟩,⟨Z2441,Z7204,Z2441,Z2441⟩,⟨Z3551,(R Z7846 u47 47),Z3551,Z3551⟩⟩,⟨⟨Z751,Z5262,Z751,Z751⟩,⟨(R (R u32 Z1630 32) u64 64),Z6578,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2696,Z7429,Z2696,Z2696⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R (R Z5461 u91 91) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,Z6933,Z1963,Z1963⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z7639 u110 110),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨Z316,(R (R Z5008 u15 15) u120 120),Z316,Z316⟩,⟨(R u57 Z1239 57),(R Z5740 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z7095 u74 74),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3357,(R Z7726 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),(R Z5140 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,(R Z6222 u47 47),Z1476,Z1476⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z7242,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R Z5316 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),(R (R Z6706 u47 47) u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),Z7451,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4710 u120 120) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1102,Z1102⟩,⟨Z2008,(R Z6978 u110 110),Z2008,Z2008⟩,⟨(R u121 Z3037 121),Z7661,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5058 u86 86) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5832 u120 120) u124 124),Z1302,Z1302⟩,⟨Z2224,(R Z7126 u74 74),Z2224,Z2224⟩,⟨Z3417,(R (R Z7763 u47 47) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5180 u86 86) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6330,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2585,(R (R Z7291 u47 47) u64 64),Z2585,Z2585⟩,Z3651⟩,⟨⟨Z899,Z5339,Z899,Z899⟩,⟨Z1808,Z6762,Z1808,Z1808⟩,⟨(R u53 Z2759 53),(R Z7476 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4923 u15 15),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1165,Z5560,Z1165,Z1165⟩,⟨(R u48 Z2032 48),Z7022,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R (R Z7684 u64 64) u110 110),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z5082 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1347,Z5994,Z1347,Z1347⟩,⟨(R Z2316 u47 47),(R (R Z7172 u64 64) u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z735,(R Z5216 u91 91),Z735,Z735⟩,⟨Z1599,Z6449,Z1599,Z1599⟩,⟨Z2661,Z7401,Z2661,Z2661⟩,Z3735⟩,⟨⟨(R Z964 u91 91),(R Z5386 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z6825 u110 110),Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7518 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4302 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z5425 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z6886 u74 74),Z1935,Z1935⟩,⟨(R u57 Z2920 57),(R Z7596 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z251,(R Z4970 u15 15),Z251,Z251⟩,⟨(R u32 Z1197 32),Z5679,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7070 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3317,Z7712,Z3317,Z3317⟩⟩,⟨⟨Z541,(R (R Z5111 u86 86) u120 120),Z541,Z541⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6122 u74 74),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2445,Z7220,Z2445,Z2445⟩,⟨Z3568,(R (R Z7852 u47 47) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z755,(R Z5281 u120 120),Z755,Z755⟩,⟨(R u1 Z1663 1),(R Z6638 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z7433 u64 64),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4552,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5478 u91 91) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),Z6940,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2999,Z7646,Z2999,Z2999⟩⟩,⟨⟨Z329,(R Z5030 u15 15),Z329,Z329⟩,⟨(R u57 Z1248 57),Z5790,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z7110 u74 74),Z2204,Z2204⟩,⟨Z3375,(R Z7730 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R Z5157 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),Z6270,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7255,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3615⟩,⟨⟨(R u65 Z854 65),(R Z5322 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1755 106),Z6725,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2741 117),Z7455,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R Z5528 u120 120),Z1137,Z1137⟩,⟨Z2013,(R Z6988 u110 110),Z2013,Z2013⟩,⟨(R Z3074 u64 64),Z7667,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5064 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,(R Z5859 u120 120),Z1311,Z1311⟩,⟨Z2236,(R (R Z7136 u64 64) u74 74),Z2236,Z2236⟩,⟨Z3424,(R Z7779 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1557 32),Z6350,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2608 u122 122),Z7341,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3675⟩,⟨⟨(R Z915 u86 86),Z5357,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1816 u100 100),Z6784,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7481,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4941 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1172,Z5572,Z1172,Z1172⟩,⟨(R u48 Z2044 48),(R Z7026 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7688,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5087 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,Z6022,Z1364,Z1364⟩,⟨(R Z2321 u47 47),Z7186,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3505,(R (R Z7831 u47 47) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z739,Z5223,Z739,Z739⟩,⟨(R u32 Z1607 32),Z6486,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2668,(R Z7408 u47 47),Z2668,Z2668⟩,Z3741⟩,⟨⟨(R Z969 u91 91),(R Z5393 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),(R Z6835 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),Z7537,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4356 u91 91) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z5430 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,Z6903,Z1944,Z1944⟩,⟨(R u57 Z2927 57),Z7603,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4975 u15 15) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1205,(R Z5694 u120 120),Z1205,Z1205⟩,⟨(R u121 Z2121 121),(R Z7074 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7718,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z548 4),(R Z5129 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R Z6146 u74 74),Z1450,Z1450⟩,⟨(R Z2449 u112 112),Z7229,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3577⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5298,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u65 Z1698 65),(R Z6658 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),Z7438,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4676,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R Z5485 u91 91) u124 124),Z1087,Z1087⟩,⟨Z1977,Z6948,Z1977,Z1977⟩,⟨(R u57 Z3003 57),Z7652,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5044 u15 15) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5806,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),(R (R Z7114 u74 74) u110 110),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3382,(R Z7737 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z5162 u86 86) u124 124),Z599,Z599⟩,⟨(R Z1499 u125 125),Z6298,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7263,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨Z875,Z5328,Z875,Z875⟩,⟨Z1773,(R Z6736 u74 74),Z1773,Z1773⟩,⟨(R u117 Z2747 117),Z7459,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4912 u15 15) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1152,Z5537,Z1152,Z1152⟩,⟨Z2022,Z6995,Z2022,Z2022⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7674 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5069 u86 86) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z5958 u74 74),Z1319,Z1319⟩,⟨(R u48 Z2248 48),(R (R Z7159 u74 74) u110 110),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3441,(R Z7786 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z5194,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1564,Z6378,Z1564,Z1564⟩,⟨Z2623,(R Z7361 u64 64),Z2623,Z2623⟩,Z3683⟩,⟨⟨Z928,Z5364,Z928,Z928⟩,⟨(R u4 Z1827 4),(R Z6803 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2807 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4949 u15 15) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R Z5577 u120 120),Z1178,Z1178⟩,⟨Z2060,(R (R Z7035 u47 47) u64 64),Z2060,Z2060⟩,⟨Z3243,Z7695,Z3243,Z3243⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5094 u86 86) u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1396,Z6050,Z1396,Z1396⟩,⟨(R (R Z2345 u110 110) u125 125),Z7191,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,(R (R Z7837 u47 47) u110 110),Z3531,Z3531⟩⟩,⟨⟨Z743,Z5229,Z743,Z743⟩,⟨(R u32 Z1612 32),Z6494,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2673,Z7414,Z2673,Z2673⟩,Z3759⟩,⟨⟨(R u4 Z978 4),(R Z5404 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6842,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2866,(R Z7562 u110 110),Z2866,Z2866⟩,(R Z4157 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4196 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R Z5412 u120 120) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z6868 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),Z7576,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4957 u15 15) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z5585 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z7049 u74 74) u110 110),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3256,Z7700,Z3256,Z3256⟩⟩,⟨⟨Z493,(R (R Z5101 u86 86) u91 91),Z493,Z493⟩,⟨(R u32 Z1407 32),(R Z6090 u47 47),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2438,Z7200,Z2438,Z2438⟩,⟨Z3543,(R Z7842 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z748,Z5247,Z748,Z748⟩,⟨(R u32 Z1623 32),(R Z6521 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2683,Z7425,Z2683,Z2683⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4500 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5451 u91 91) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,⟨(R u121 Z2942 121),Z7635,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4996 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5721 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z7081 u64 64) u74 74),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3352,(R Z7723 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5135 u86 86) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z6206,Z1473,Z1473⟩,⟨(R u48 Z2467 48),(R Z7235 u47 47),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3593⟩,⟨⟨Z811,(R (R Z5307 u120 120) u124 124),Z811,Z811⟩,⟨(R Z1734 u42 42),(R (R Z6690 u47 47) u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z7443 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4696 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R Z5499 u91 91) u120 120),Z1098,Z1098⟩,⟨(R Z2001 u47 47),Z6973,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3014 57),Z7658,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5053 u15 15) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5825 u124 124),Z1288,Z1288⟩,⟨Z2221,(R Z7122 u74 74),Z2221,Z2221⟩,⟨Z3412,Z7757,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z628 78),(R Z5171 u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1511 32),Z6314,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2576,(R Z7282 u64 64),Z2576,Z2576⟩,Z3642⟩,⟨⟨Z888,Z5335,Z888,Z888⟩,⟨Z1789,Z6752,Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z7468,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4918 u15 15) u86 86) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z5554,Z1161,Z1161⟩,⟨Z2028,(R Z7006 u47 47),Z2028,Z2028⟩,⟨(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z7679 u47 47),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5077 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5978,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z7168 u74 74) u110 110),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3489,(R Z7794 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z732,(R Z5208 u91 91),Z732,Z732⟩,⟨Z1593,Z6426,Z1593,Z1593⟩,⟨Z2649,(R Z7397 u64 64),Z2649,Z2649⟩,Z3721⟩,⟨⟨Z942,(R Z5370 u124 124),Z942,Z942⟩,⟨(R u4 Z1836 4),Z6821,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z7512,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4057 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4289,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z5420 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R (R Z6880 u64 64) u110 110),Z1928,Z1928⟩,⟨(R u57 Z2916 57),Z7586,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z228,(R (R (R Z4963 u15 15) u91 91) u124 124),Z228,Z228⟩,⟨(R u32 Z1191 32),(R Z5660 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2099 57),(R Z7059 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3261 u125 125),(R Z7704 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5107 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6110 u74 74),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2442,Z7209,Z2442,Z2442⟩,⟨Z3563,(R (R Z7847 u47 47) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z752,Z5263,Z752,Z752⟩,⟨(R (R u32 Z1631 32) u64 64),Z6581,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7430 u110 110),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4538 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5475 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6934,Z1966,Z1966⟩,⟨(R u57 Z2948 57),(R Z7640 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z322,(R (R Z5009 u15 15) u124 124),Z322,Z322⟩,⟨(R u57 Z1242 57),(R Z5744 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z7105 u74 74),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨Z3359,(R (R Z7727 u47 47) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),(R Z5142 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,Z6226,Z1479,Z1479⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z7244 u110 110),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3609⟩,⟨⟨(R u65 Z845 65),(R Z5318 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z6710 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2737 117),(R Z7452 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4711 u120 120) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5521,Z1129,Z1129⟩,⟨Z2009,Z6980,Z2009,Z2009⟩,⟨(R u121 Z3039 121),(R Z7663 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5059 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R Z5834 u120 120),Z1305,Z1305⟩,⟨Z2225,(R (R Z7127 u64 64) u74 74),Z2225,Z2225⟩,⟨Z3418,(R (R Z7765 u64 64) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z635 78),(R Z5182 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z6334 u110 110),Z1553,Z1553⟩,⟨Z2598,(R Z7292 u64 64),Z2598,Z2598⟩,Z3671⟩,⟨⟨(R Z911 u86 86),Z5352,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1813 u100 100),Z6779,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u53 Z2760 53),Z7477,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩,⟨⟨⟨Z175,(R (R Z4937 u15 15) u91 91),Z175,Z175⟩,⟨Z1166,Z5561,Z1166,Z1166⟩,⟨Z2033,(R Z7023 u110 110),Z2033,Z2033⟩,⟨Z3211,(R Z7685 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z402 1),(R Z5083 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1349,Z6002,Z1349,Z1349⟩,⟨(R Z2318 u47 47),Z7173,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3498,(R (R Z7814 u64 64) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z736,(R (R Z5218 u91 91) u120 120),Z736,Z736⟩,⟨(R (R Z1600 u91 91) u96 96),Z6469,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2665,Z7402,Z2665,Z2665⟩,Z3737⟩,⟨⟨Z966,(R Z5387 u124 124),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6827,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),Z7520,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4104 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4304 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z5426 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R (R Z6897 u74 74) u110 110),Z1937,Z1937⟩,⟨(R u57 Z2921 57),Z7599,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4971 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1198,(R Z5683 u120 120),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7071 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3323,Z7713,Z3323,Z3323⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5112 u86 86) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6126 u74 74),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2446,Z7221,Z2446,Z2446⟩,Z3570⟩,⟨⟨Z756,Z5286,Z756,Z756⟩,⟨(R u1 Z1668 1),(R Z6642 u47 47),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7434,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4612 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5482 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z6941,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3000 57),(R Z7648 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z330,(R (R Z5033 u15 15) u124 124),Z330,Z330⟩,⟨(R u57 Z1253 57),(R Z5792 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u47 47),(R Z7111 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3376,(R (R Z7731 u47 47) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z589 68),(R Z5159 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u125 125),(R Z6278 u110 110),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3616⟩,⟨⟨Z864,(R (R Z5323 u91 91) u120 120),Z864,Z864⟩,⟨(R Z1761 u100 100),(R Z6730 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2742 117),Z7456,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4907 u15 15) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1143,(R Z5529 u124 124),Z1143,Z1143⟩,⟨Z2014,(R Z6989 u47 47),Z2014,Z2014⟩,⟨(R Z3075 u64 64),Z7671,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z5065 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R Z5861 u124 124),Z1313,Z1313⟩,⟨Z2238,(R Z7139 u74 74),Z2238,Z2238⟩,⟨Z3425,Z7782,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5189 u86 86) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1558 32),Z6354,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2610 u122 122),(R Z7342 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3677⟩,⟨⟨(R Z916 u86 86),(R Z5359 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1817,Z6787,Z1817,Z1817⟩,⟨(R u117 Z2785 117),(R (R Z7483 u47 47) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4943 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,(R Z5573 u120 120),Z1174,Z1174⟩,⟨(R u48 Z2047 48),(R Z7027 u110 110),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7691,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5088 u86 86) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1365,(R Z6030 u74 74),Z1365,Z1365⟩,⟨Z2334,(R Z7187 u64 64),Z2334,Z2334⟩,⟨Z3527,(R Z7832 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z740,Z5224,Z740,Z740⟩,⟨(R u32 Z1608 32),Z6487,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2669,Z7409,Z2669,Z2669⟩,Z3749⟩,⟨⟨Z970,(R Z5394 u124 124),Z970,Z970⟩,⟨(R u53 Z1887 53),(R Z6836 u47 47),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2846 117),(R Z7554 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4125 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4401,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z5445 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z6904,Z1945,Z1945⟩,⟨(R u57 Z2929 57),(R Z7620 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,(R (R Z4976 u15 15) u124 124),Z281,Z281⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5695 u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),(R Z7075 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R Z7719 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),(R Z5130 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,(R (R Z6154 u74 74) u110 110),Z1469,Z1469⟩,⟨(R Z2450 u112 112),Z7230,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3579⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5299 u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u65 Z1700 65),(R Z6661 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),Z7439,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3806⟩⟩,⟨⟨⟨Z88,(R Z4679 u120 120),Z88,Z88⟩,⟨Z1088,(R Z5494 u91 91),Z1088,Z1088⟩,⟨Z1981,(R Z6958 u64 64),Z1981,Z1981⟩,⟨(R u57 Z3010 57),Z7653,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5046 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z5807 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R (R Z7115 u47 47) u74 74),Z2216,Z2216⟩,⟨Z3384,(R Z7740 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5164 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩,⟨⟨Z879,Z5329,Z879,Z879⟩,⟨Z1776,(R Z6742 u74 74),Z1776,Z1776⟩,⟨(R u117 Z2748 117),(R Z7460 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4913 u15 15) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z5538 u120 120),Z1153,Z1153⟩,⟨Z2024,(R Z6998 u47 47),Z2024,Z2024⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7675 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5070 u86 86) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,Z5962,Z1325,Z1325⟩,⟨Z2250,(R (R Z7160 u47 47) u74 74),Z2250,Z2250⟩,⟨Z3443,(R Z7787 u110 110),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z5200,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1566,(R Z6386 u110 110),Z1566,Z1566⟩,⟨Z2634,Z7368,Z2634,Z2634⟩,Z3684⟩,⟨⟨Z935,Z5365,Z935,Z935⟩,⟨(R u4 Z1828 4),(R Z6805 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2808 53),(R Z7488 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4951 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R Z5578 u124 124),Z1179,Z1179⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7038 u74 74),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3244,(R Z7696 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5096 u86 86) u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1398,Z6058,Z1398,Z1398⟩,⟨(R (R Z2346 u110 110) u125 125),Z7193,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3536,(R Z7838 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z744,Z5230,Z744,Z744⟩,⟨(R u32 Z1614 32),Z6509,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2677,Z7417,Z2677,Z2677⟩,Z3760⟩,⟨⟨(R u4 Z980 4),(R Z5405 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6846,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,(R (R Z7565 u47 47) u64 64),Z2878,Z2878⟩,(R Z4159 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4236,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z5414 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z6872,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2884 u64 64),(R Z7577 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4958 u15 15) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,Z5654,Z1186,Z1186⟩,⟨Z2083,(R Z7051 u74 74),Z2083,Z2083⟩,⟨(R Z3258 u125 125),(R Z7701 u110 110),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z514 u15 15),(R Z5103 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1412 32),Z6094,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2439,(R Z7201 u64 64),Z2439,Z2439⟩,⟨Z3548,(R (R Z7843 u47 47) u110 110),Z3548,Z3548⟩⟩,⟨⟨Z749,(R Z5254 u120 120),Z749,Z749⟩,⟨(R (R u32 Z1628 32) u64 64),Z6526,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2684,Z7426,Z2684,Z2684⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4504 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5453 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z6915,Z1957,Z1957⟩,⟨(R u121 Z2943 121),Z7637,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4998 u15 15) u120 120),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5722 u124 124),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z7083 u74 74),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z3353,(R Z7724 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),(R Z5137 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z6210,Z1474,Z1474⟩,⟨(R u48 Z2469 48),(R Z7237 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R Z5313 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z6694 u110 110),Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z7444,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4700 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R Z5500 u91 91) u124 124),Z1100,Z1100⟩,⟨Z2004,Z6976,Z2004,Z2004⟩,⟨(R u57 Z3015 57),(R Z7659 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5055 u15 15) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,Z5827,Z1299,Z1299⟩,⟨Z2222,(R (R Z7124 u74 74) u110 110),Z2222,Z2222⟩,⟨Z3413,(R Z7758 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z629 78),(R Z5178 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1532 78),Z6322,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2581,(R (R Z7287 u47 47) u110 110),Z2581,Z2581⟩,Z3644⟩,⟨⟨Z890,(R Z5336 u120 120),Z890,Z890⟩,⟨Z1802,Z6753,Z1802,Z1802⟩,⟨(R u53 Z2756 53),Z7472,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4920 u15 15) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z5555 u120 120),Z1163,Z1163⟩,⟨Z2029,Z7007,Z2029,Z2029⟩,⟨(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R Z7681 u64 64),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5079 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5982,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2295,(R (R Z7170 u47 47) u74 74),Z2295,Z2295⟩,⟨Z3491,(R (R Z7795 u47 47) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z733,(R Z5210 u91 91),Z733,Z733⟩,⟨Z1594,(R Z6434 u110 110),Z1594,Z1594⟩,⟨Z2659,Z7399,Z2659,Z2659⟩,Z3722⟩,⟨⟨Z950,Z5382,Z950,Z950⟩,⟨(R u4 Z1837 4),Z6823,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),Z7513,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4059 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z5422 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R Z6882 u47 47) u64 64),Z1931,Z1931⟩,⟨(R u57 Z2917 57),(R Z7594 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4965 u15 15) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5676 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2100 57),(R Z7066 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3263 u125 125),Z7706,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z532,(R Z5109 u86 86),Z532,Z532⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6114 u74 74),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2443,(R Z7211 u110 110),Z2443,Z2443⟩,⟨Z3564,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3564,Z3564⟩⟩,⟨⟨Z753,(R Z5264 u120 120),Z753,Z753⟩,⟨(R (R u32 Z1632 32) u64 64),Z6594,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7431 u47 47),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4540 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5476 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z6935,Z1969,Z1969⟩,⟨(R u57 Z2950 57),Z7641,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z327,(R Z5011 u15 15),Z327,Z327⟩,⟨(R u57 Z1244 57),Z5746,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z7107 u74 74),Z2189,Z2189⟩,⟨Z3372,(R Z7728 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5144 u86 86) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,Z6234,Z1484,Z1484⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7246,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R Z5319 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6716,Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z7453,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4712 u120 120) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,Z5523,Z1132,Z1132⟩,⟨Z2010,(R Z6981 u64 64),Z2010,Z2010⟩,⟨Z3072,Z7665,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z365 68),(R Z5061 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1309,(R Z5854 u124 124),Z1309,Z1309⟩,⟨Z2233,(R Z7131 u74 74),Z2233,Z2233⟩,⟨Z3420,(R (R Z7767 u47 47) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z641,(R (R Z5183 u86 86) u120 120),Z641,Z641⟩,⟨(R u32 Z1554 32),(R Z6338 u47 47),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2602,Z7330,Z2602,Z2602⟩,Z3672⟩,⟨⟨(R Z913 u86 86),Z5354,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1814 u100 100),Z6781,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2763 53),(R Z7478 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4938 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R Z5562 u120 120),Z1167,Z1167⟩,⟨(R u48 Z2038 48),(R Z7024 u47 47),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7686 u47 47) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5084 u86 86) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,Z6006,Z1358,Z1358⟩,⟨(R Z2319 u47 47),Z7176,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3500,(R Z7820 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z737,(R (R Z5219 u91 91) u124 124),Z737,Z737⟩,⟨(R (R Z1601 u91 91) u96 96),Z6470,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,Z7405,Z2666,Z2666⟩,Z3738⟩,⟨⟨(R Z967 u91 91),Z5389,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6828 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),Z7525,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4108 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4311,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R (R Z6900 u64 64) u74 74),Z1939,Z1939⟩,⟨(R u57 Z2922 57),(R Z7601 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4973 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1200 32),Z5686,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7072 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3331,(R Z7715 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R Z544 u91 91),(R Z5114 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6130 u74 74),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2447,(R Z7223 u110 110),Z2447,Z2447⟩,Z3572⟩,⟨⟨Z757,(R Z5288 u120 120),Z757,Z757⟩,⟨(R u65 Z1689 65),Z6653,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z7435,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4636 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5483 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1975 u110 110),(R Z6942 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3001 57),(R Z7649 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R Z5042 u15 15),Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z5803 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u47 47),(R Z7112 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3378,(R Z7732 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z590 68),(R Z5160 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1497 u125 125),Z6286,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7259,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3617⟩,⟨⟨Z866,(R (R Z5324 u91 91) u124 124),Z866,Z866⟩,⟨Z1765,(R Z6733 u74 74),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z7457 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4909 u15 15) u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1146,Z5533,Z1146,Z1146⟩,⟨Z2016,Z6990,Z2016,Z2016⟩,⟨(R Z3077 u64 64),(R Z7672 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z5067 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1314,(R (R Z5870 u120 120) u124 124),Z1314,Z1314⟩,⟨Z2241,(R Z7143 u74 74),Z2241,Z2241⟩,⟨Z3427,(R Z7783 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5191 u86 86) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1560 32),Z6358,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2611 u122 122),Z7351,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3680⟩,⟨⟨Z917,(R Z5360 u124 124),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6791,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u126 (R u117 Z2787 117) 126),(R Z7484 u110 110),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4946 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,(R Z5574 u124 124),Z1176,Z1176⟩,⟨(R u48 Z2050 48),(R Z7030 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3237 u47 47),(R Z7693 u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5090 u86 86) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R (R Z2342 u110 110) u125 125),Z7189,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,(R Z7834 u47 47),Z3528,Z3528⟩⟩,⟨⟨Z741,Z5226,Z741,Z741⟩,⟨(R u32 Z1609 32),(R Z6489 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2671,Z7411,Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u4 Z973 4),Z5396,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6837,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),Z7555,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z5448 u91 91),Z1018,Z1018⟩,⟨Z1947,Z6905,Z1947,Z1947⟩,⟨(R u121 Z2936 121),(R (R Z7631 u47 47) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4978 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5699 u124 124),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7076 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7720 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),(R Z5132 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R (R Z6158 u47 47) u74 74),Z1470,Z1470⟩,⟨(R Z2451 u112 112),Z7232,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3586⟩,⟨⟨(R u78 Z785 78),(R Z5300 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1706,(R Z6662 u47 47),Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z7440 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4680 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R (R Z5495 u91 91) u120 120),Z1090,Z1090⟩,⟨Z1983,Z6964,Z1983,Z1983⟩,⟨(R u57 Z3011 57),Z7654,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5047 u15 15) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z5811 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R Z7116 u74 74),Z2217,Z2217⟩,⟨Z3385,(R Z7747 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5166 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1501 32),Z6305,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7279 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨Z882,Z5331,Z882,Z882⟩,⟨Z1782,(R (R Z6745 u47 47) u74 74),Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7461,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4915 u15 15) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,(R Z5539 u124 124),Z1157,Z1157⟩,⟨Z2025,Z6999,Z2025,Z2025⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7676,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5073 u86 86) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1336 u122 122),Z5966,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2259 48),(R Z7161 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3445,(R Z7788 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5202,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1568,Z6394,Z1568,Z1568⟩,⟨Z2635,(R Z7385 u47 47),Z2635,Z2635⟩,Z3691⟩,⟨⟨Z938,Z5367,Z938,Z938⟩,⟨(R u4 Z1831 4),Z6816,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2809 53),Z7501,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4049 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4952 u15 15) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,Z5580,Z1180,Z1180⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7041 u74 74),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3245,Z7697,Z3245,Z3245⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5097 u86 86) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1399 32),Z6074,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2347 u125 125),Z7195,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3538,(R (R Z7839 u64 64) u110 110),Z3538,Z3538⟩⟩,⟨⟨Z745,(R Z5231 u120 120),Z745,Z745⟩,⟨(R u32 Z1617 32),Z6510,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2678,Z7421,Z2678,Z2678⟩,Z3762⟩,⟨⟨(R u4 Z982 4),Z5407,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z6847 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2880 u64 64),Z7567,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4168 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25259 ok25259)
