import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s27260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1026913085091496068) (lf 1144039662160740410) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182422974478) (lf 1153009475066789902) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 679987)) (node (node (lf 1812062219) (lf 17046741076) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 9298167939321234718810) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 7305658338692754096160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056379)) (node (node (lf 10256632912558071889926) (lf 102260219002924) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 1022405086678351898) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179297) (lf 140752388063326) (lf 123710025179297) (lf 123710025179297)) (lf 3277079)) (node (node (lf 14832607393) (lf 1144040761269731380) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 104466221916222) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3490125))) (node (node (node (lf 1597579) (lf 17046011911) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 139652338729036) (lf 3825541159) (lf 3825541159)) (node (lf 123159329702032) (lf 990906276760911886) (lf 123159329702032) (lf 123159329702032)) (lf 8389566565)) (node (node (lf 1187983) (lf 1080983766396960858) (lf 1187983) (lf 1187983)) (node (lf 12148170899) (lf 1144046262049177700) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1153018272636338212) (lf 15101272217) (lf 15101272217)) (lf 9445881521099734106302)) (node (node (lf 2214797333) (lf 126450682986540) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 1022424878290599968) (lf 12416622745) (lf 12416622745)) (node (lf 9445746396616225063072) (lf 8191327255104513048646) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3309861)) (node (node (lf 12819112087) (lf 139650191228982) (lf 12819112087) (lf 12819112087)) (node (lf 127008023044291) (lf 1022424880303865918) (lf 127008023044291) (lf 127008023044291)) (lf 9224444023323630321834) (lf 3227993))) (node (node (node (lf 581639) (lf 1080963975187660854) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 1080981565829988436) (lf 3959791659) (lf 3959791659)) (node (lf 46734814781461) (lf 1153018271562596372) (lf 46734814781461) (lf 46734814781461)) (lf 2023655)) (node (node (lf 14026940559) (lf 1035953267681312868) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 124809334849548) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 1153022671488221232) (lf 15101305051) (lf 15101305051)) (lf 3195139)) (node (node (lf 1269787) (lf 1135032458745249836) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 124809335046180) (lf 12685107381) (lf 12685107381)) (lf 15369543845) (lf 3424567)) (node (node (lf 999887088542466190) (lf 9298239977124063477814) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646791) (lf 124809335472216) (lf 1646791) (lf 1646791)) (lf 925807) (lf 3375461))) (node (node (node (lf 1253511) (lf 138547525812300) (lf 1253511) (lf 1253511)) (node (lf 12819243175) (lf 8265123247394833252438) (lf 12819243175) (lf 12819243175)) (node (lf 103367511432038389123694614) (lf 990893083158052886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248985273)) (node (node (lf 10403111059) (lf 139654083960944) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1022424877485293588) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587355) (lf 140750106329144) (lf 17114587355) (lf 17114587355)) (lf 3244301)) (node (node (lf 12550627467) (lf 139650056945716) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 120958091026480) (lf 4228325425) (lf 4228325425)) (lf 1892521) (lf 3547567)) (node (node (lf 1335331) (lf 8043744288718243676218) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 7674638245168773726220) (lf 14698504331) (lf 14698504331)) (lf 141303419363505) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 6510223437) (lf 7674638246268285353998) (lf 6510223437) (lf 6510223437)) (lf 2007251)) (node (node (lf 13624254603) (lf 981902375571374166) (lf 13624254603) (lf 13624254603)) (node (lf 131953274978448) (lf 9298194960918998990938) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332287348821) (lf 1153022670414479392) (lf 53332287348821) (lf 53332287348821)) (lf 208915598884972)) (node (node (lf 14429659287) (lf 139650459451436) (lf 14429659287) (lf 14429659287)) (node (lf 31339772813353) (lf 124807187480602) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890961569) (lf 1153040264614051902) (lf 123709890961569) (lf 123709890961569)) (lf 3195163)) (node (node (lf 14832607373) (lf 837769591349788726) (lf 14832607373) (lf 14832607373)) (node (lf 97926090784102505085681668) (lf 108864268427334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941731) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 98961684070407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 139652607197260) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898621072) (lf 1153040261392826382) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 7852564533)) (node (node (lf 2214731791) (lf 139652607565914) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 1144052859253260390) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 990896382632509476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249067261)) (node (node (lf 5972959257) (lf 1026938369496236076) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 124809335013408) (lf 34638576050203) (lf 34638576050203)) (node (lf 811043) (lf 990910679236673616) (lf 811043) (lf 811043)) (lf 3309863)) (node (node (lf 14966841505) (lf 8412697182392592056374) (lf 14966841505) (lf 14966841505)) (node (lf 1035945575462789254) (lf 1022435875957178438) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7584194637) (lf 3359067))) (node (node (node (lf 1630343) (lf 102263641767994) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 1035947767908483156) (lf 1532075) (lf 1532075)) (node (lf 12544308434414017740820) (lf 990896381558767636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959)) (node (node (lf 11879587985) (lf 139653278367751) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025301) (lf 103363623280654) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 999902483181191216) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 1270064574753816586) (lf 139654083772460) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 138551150198964) (lf 124807187578918) (lf 138551150198964) (lf 138551150198964)) (lf 13208400242012121219110) (lf 3359035)) (node (node (lf 999903581216882830) (lf 1008908577555447866) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14564335817) (lf 17181671523) (lf 14564335817) (lf 14564335817)) (lf 1974511) (lf 3506533))) (node (node (node (lf 1253509) (lf 17046757452) (lf 1253509) (lf 1253509)) (node (lf 16040468623) (lf 8855446079352376918102) (lf 16040468623) (lf 16040468623)) (node (lf 135804653084887) (lf 8191291199919214952470) (lf 135804653084887) (lf 135804653084887)) (lf 2105561)) (node (node (lf 1220629) (lf 139654889267324) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 140752723279892) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690018385) (lf 140752253812792) (lf 53332690018385) (lf 53332690018385)) (lf 3211535)) (node (node (lf 12684894363) (lf 1035926877187506228) (lf 12684894363) (lf 12684894363)) (node (lf 175926021652528) (lf 140752723509296) (lf 175926021652528) (lf 175926021652528)) (lf 1876137) (lf 3227973)) (node (node (lf 12013838499) (lf 1144031965579231290) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 140750105968652) (lf 44535388872717) (lf 44535388872717)) (lf 17248952529) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 98965106622469) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 119852807913548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 140750105985038) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 1155085) (lf 1135024762768031830) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1144052858447954010) (lf 3959873587) (lf 3959873587)) (node (lf 103971162662587912732344344) (lf 1153029267484344352) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 139104127525053)) (node (node (lf 118209782145171) (lf 126450682921004) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 124809334964250) (lf 3825639449) (lf 3825639449)) (node (lf 141302345441489) (lf 8191246189211708604484) (lf 141302345441489) (lf 141302345441489)) (lf 3178785)) (node (node (lf 990895282853200012) (lf 981884780365316150) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026930679425286276) (lf 124809066807384) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958115) (lf 3424597))) (node (node (node (lf 565253) (lf 139650057412660) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1080989262411497548) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 5903633724897170210836) (lf 6107619411) (lf 6107619411)) (lf 2007221)) (node (node (lf 3288473613) (lf 1080987064797626464) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1022407284762116108) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 140752253648932) (lf 122610379350227) (lf 122610379350227)) (lf 17249067233)) (node (node (lf 12416393367) (lf 1080983764853276716) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 1022408385884373028) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859747) (lf 140752254009424) (lf 1859747) (lf 1859747)) (lf 3457325)) (node (node (lf 12819062927) (lf 8412724203990356328502) (lf 12819062927) (lf 12819062927)) (node (lf 5436416071) (lf 972891875365814352) (lf 5436416071) (lf 5436416071)) (lf 7315693613) (lf 3490139))) (node (node (node (lf 204805) (lf 1026922978682372154) (lf 204805) (lf 204805)) (node (lf 26941055131661) (lf 1080987063388209236) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317923927) (lf 1153040261795479572) (lf 65427317923927) (lf 65427317923927)) (lf 16577650871)) (node (node (lf 1204243) (lf 1135033558256893957) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1022431474152505358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087639) (lf 1153030368069730352) (lf 6376087639) (lf 6376087639)) (lf 3178761)) (node (node (lf 1269899) (lf 8855256909476329340980) (lf 1269899) (lf 1269899)) (node (lf 12819325111) (lf 103365904982064) (lf 12819325111) (lf 12819325111)) (lf 15503777959) (lf 3506491)) (node (node (lf 1297089471455625232) (lf 1135009369000869946) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 630859) (lf 140754334498910) (lf 630859) (lf 630859)) (lf 1974385) (lf 3424615))) (node (node (node (lf 1384593) (lf 123154228576340) (lf 1384593) (lf 1384593)) (node (lf 1071953479747289230) (lf 8855464093750886432854) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609976631447) (lf 1153009475872096282) (lf 122609976631447) (lf 122609976631447)) (lf 1153056760913395896)) (node (node (lf 10182981044251920580612) (lf 100061195714604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 1022413882503069718) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457315920) (lf 140750643232836) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195157)) (node (node (lf 14832328853) (lf 1144031965176578100) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 124807187726392) (lf 4765294659) (lf 4765294659)) (lf 909421) (lf 3162439)) (node (node (lf 1351717) (lf 8855419042361449857082) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 1153040261258608652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9445818464107209818288) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 98964972404780) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 17046339660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461164236816) (lf 8191237152325639897102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 1008926172224684122) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959840787) (lf 1144046261780742240) (lf 3959840787) (lf 3959840787)) (node (lf 15101272279) (lf 1153043561135718432) (lf 15101272279) (lf 15101272279)) (lf 9445872513899808129212)) (node (node (lf 1677910037) (lf 117653516222508) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 1022418281220735008) (lf 12416639157) (lf 12416639157)) (node (lf 8302034753247350751392) (lf 1153043563551637572) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3506467)) (node (node (lf 10805797007) (lf 139650191163446) (lf 10805797007) (lf 10805797007)) (node (lf 1630279) (lf 124809469460574) (lf 1630279) (lf 1630279)) (lf 1859787) (lf 3473751))) (node (node (node (lf 1613957) (lf 963870384875814966) (lf 1613957) (lf 1613957)) (node (lf 1450153) (lf 139654083772492) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 1153009475469443092) (lf 14698569923) (lf 14698569923)) (lf 7986798679)) (node (node (lf 5436219409) (lf 139653010202720) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 124807187365900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675162) (lf 7674701309857208188966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224686305)) (node (node (lf 12416458905) (lf 1080987063388209196) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 124807187562532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 140752388325470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 14966513807) (lf 8855464076158700388406) (lf 14966513807) (lf 14966513807)) (node (lf 5973352521) (lf 120960238706768) (lf 5973352521) (lf 5973352521)) (lf 16175177957) (lf 3408225))) (node (node (node (lf 335897) (lf 117656804573260) (lf 335897) (lf 335897)) (node (lf 11068532859376786292748) (lf 139653412601940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641372183) (lf 1153009475603660822) (lf 52232641372183) (lf 52232641372183)) (lf 2023609)) (node (node (lf 10134659219) (lf 139653412872294) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1022413882368851988) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101321431) (lf 1153040263674527792) (lf 15101321431) (lf 15101321431)) (lf 3293449)) (node (node (lf 12550627467) (lf 1144016572013559860) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1022425978875985968) (lf 1564855) (lf 1564855)) (lf 1892581) (lf 3408193)) (node (node (lf 15100813465) (lf 1035930175722389562) (lf 15100813465) (lf 15100813465)) (node (lf 614411) (lf 1153003977374351372) (lf 614411) (lf 614411)) (lf 13577312605488510795824) (lf 3441003))) (node (node (node (lf 1646761) (lf 131950455947348) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 9298239994716249522262) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 8191291202118238208026) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 12147925139) (lf 1080963973643681836) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1022435872735952918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212113) (lf 999913479102775376) (lf 123710025212113) (lf 123710025212113)) (lf 3326229)) (node (node (lf 12684894357) (lf 1144037462734798900) (lf 12684894357) (lf 12684894357)) (node (lf 14161584323) (lf 1022435875017654328) (lf 14161584323) (lf 14161584323)) (lf 909411) (lf 3375437)) (node (node (lf 88255274378863047984037892) (lf 8855446063959214129210) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862225) (lf 1153002877996924942) (lf 7449862225) (lf 7449862225)) (lf 974947) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 8855473085556978401338) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920488879407054862) (lf 1153011674090078222) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 111830139851395718072385586)) (node (node (lf 9597722763) (lf 17046339591) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1144037465284935770) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 1153012774809681952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 10256777027746147745798) (lf 963872580610506796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 1022413882771505178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490641) (lf 1153030369009254462) (lf 141302345490641) (lf 141302345490641)) (lf 3293463)) (node (node (lf 12684796045) (lf 9298239976024551850036) (lf 12684796045) (lf 12684796045)) (node (lf 46734412128323) (lf 124807321976894) (lf 46734412128323) (lf 46734412128323)) (lf 614443) (lf 3359055))) (node (node (node (lf 1335443) (lf 17046757420) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1008926169741606988) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 8191291195521168441358) (lf 131955422724240) (lf 131955422724240)) (lf 8389566549)) (node (node (lf 1171595) (lf 1135026961791287386) (lf 1171595) (lf 1171595)) (node (lf 12550856883) (lf 1144052859119042660) (lf 12550856883) (lf 12550856883)) (node (lf 1008925627905540248) (lf 1153022670682914852) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445881521099733975230)) (node (node (lf 3825410069) (lf 17046339628) (lf 3825410069) (lf 3825410069)) (node (lf 833265998702641304) (lf 1022425977802244128) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 999920076843630662) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 14966595735) (lf 8412679167994082541622) (lf 14966595735) (lf 14966595735)) (node (lf 963880284776317062) (lf 124809335308356) (lf 963880284776317062) (lf 963880284776317062)) (lf 1941613) (lf 3277145))) (node (node (node (lf 1171591) (lf 139650191630390) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 139652338729044) (lf 3959775267) (lf 3959775267)) (node (lf 48933972254741) (lf 7010591491709087449108) (lf 48933972254741) (lf 48933972254741)) (lf 2023639)) (node (node (lf 10805715085) (lf 1080989263820882020) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 140752723214348) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 882808892869345328) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 50031738707987) (lf 139653278367788) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021045) (lf 140752723410980) (lf 139100906021045) (lf 139100906021045)) (lf 9003074083391570215076) (lf 3211577)) (node (node (lf 999903581619568790) (lf 1144046258962169910) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14027399365) (lf 1022439175700070488) (lf 14027399365) (lf 14027399365)) (lf 909415) (lf 3391845))) (node (node (node (lf 1384583) (lf 17046274053) (lf 1384583) (lf 1384583)) (node (lf 11879637135) (lf 8855419057754612645974) (lf 11879637135) (lf 11879637135)) (node (lf 122610110882003) (lf 140750106050582) (lf 122610110882003) (lf 122610110882003)) (lf 2007257)) (node (node (lf 12013723795) (lf 139654889177093) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1022431474555158548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17114587351) (lf 7674701319752812838968) (lf 17114587351) (lf 17114587351)) (lf 3260685)) (node (node (lf 14698111115) (lf 981883680853753908) (lf 14698111115) (lf 14698111115)) (node (lf 4228325409) (lf 124809335144496) (lf 4228325409) (lf 4228325409)) (lf 1974501) (lf 3490115)) (node (node (lf 2617548835) (lf 8486466146488078221370) (lf 2617548835) (lf 2617548835)) (node (lf 119860392116362) (lf 1153018271025725452) (lf 119860392116362) (lf 119860392116362)) (lf 132507191877809) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 1144046259230605370) (lf 30239321546787) (lf 30239321546787)) (node (lf 7583965261) (lf 1153018271159943182) (lf 7583965261) (lf 7583965261)) (lf 2007219)) (node (node (lf 10403045515) (lf 1008923973335646294) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1144040763819868250) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 936852087324147744) (lf 48934106603593) (lf 48934106603593)) (lf 1711436586065756268)) (node (node (lf 118209782161559) (lf 5637767212) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 1022424877887946778) (lf 3825655849) (lf 3825655849)) (node (lf 141302345474257) (lf 140752253861950) (lf 141302345474257) (lf 141302345474257)) (lf 3244315)) (node (node (lf 846764701211852940) (lf 837769591886659638) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 97926681079912863791333380) (lf 114361826566224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056429) (lf 3244369))) (node (node (node (lf 106501) (lf 1026919680013271092) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1026943867054456908) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 999920073085534222) (lf 1728595) (lf 1728595)) (lf 7852433461)) (node (node (lf 3288473615) (lf 1026943869403299936) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1144052859924349040) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 7674728330355460833316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 141304359002353)) (node (node (lf 5973155865) (lf 1135024762163740716) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 1022439171941974048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876195) (lf 8191327260602071187536) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 10403111055) (lf 8855419040162426601526) (lf 10403111055) (lf 10403111055)) (node (lf 1035945575395639430) (lf 1022439174492110918) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584194605) (lf 3391835))) (node (node (node (lf 204807) (lf 963872583899070522) (lf 204807) (lf 204807)) (node (lf 1400971) (lf 1080983764853276756) (lf 1400971) (lf 1400971)) (node (lf 1761367) (lf 8191246162823429537812) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 14027071633) (lf 139653278654564) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 124807187382286) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690034775) (lf 140750106263600) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)) (node (node (lf 1270064576834265106) (lf 139654889177132) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 1022425978204897318) (lf 1564735) (lf 1564735)) (lf 108203214782563297027211302) (lf 3391803)) (node (node (lf 1318945) (lf 1026922976333365306) (lf 1318945) (lf 1318945)) (node (lf 1712329) (lf 17181728988) (lf 1712329) (lf 1712329)) (lf 17114718439) (lf 3539301))) (node (node (node (lf 1384581) (lf 117656670355540) (lf 1384581) (lf 1384581)) (node (lf 12819161231) (lf 9298167937122211463254) (lf 12819161231) (lf 12819161231)) (node (lf 122610110881943) (lf 1153035863883120662) (lf 122610110881943) (lf 122610110881943)) (lf 2105529)) (node (node (lf 46732801122323) (lf 98961147199532) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 140754333892628) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 1153043562746331192) (lf 53332690018337) (lf 53332690018337)) (lf 3244303)) (node (node (lf 14832378011) (lf 139650057011252) (lf 14832378011) (lf 14832378011)) (node (lf 175926021652512) (lf 140749300523056) (lf 175926021652512) (lf 175926021652512)) (lf 1974473) (lf 3260741)) (node (node (lf 11476983971) (lf 8265123232001670463546) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 1153030365653811212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17248952497) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 100064618266629) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 123151745450060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395921) (lf 1153025967741452302) (lf 53331750395921) (lf 53331750395921)) (lf 2023603)) (node (node (lf 42334217707533) (lf 1135024762902249558) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405347) (lf 1144039664710877280) (lf 3691405347) (lf 3691405347)) (node (lf 12691760790363645214744) (lf 1153035864554209312) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 131948912148524) (lf 14429905047) (lf 14429905047)) (node (lf 11511025036863824265240) (lf 140752723329050) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622460577) (lf 8191291225207982391364) (lf 123709622460577) (lf 123709622460577)) (lf 3211553)) (node (node (lf 990895282450497676) (lf 1008906378532192310) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026930679425286276) (lf 14765490275) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056431) (lf 3473749))) (node (node (node (lf 1155205) (lf 139650056749063) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 139653278367820) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 6789077440436839301140) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 5435957261) (lf 1080987064931844192) (lf 5435957261) (lf 5435957261)) (node (lf 11363446580124630417428) (lf 1022413881831981068) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610379350171) (lf 1153018272770555942) (lf 122610379350171) (lf 122610379350171)) (lf 141304358904033)) (node (node (lf 14563877015) (lf 1135026961187029036) (lf 14563877015) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 1022413883442593828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 1153043564356943952) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 14966546575) (lf 9298167919530025418806) (lf 14966546575) (lf 14966546575)) (node (lf 5973286983) (lf 1022435876628267088) (lf 5973286983) (lf 5973286983)) (lf 8389501005) (lf 3539291))) (node (node (node (lf 204817) (lf 1080966174210916410) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 1135030259721961556) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 140752253517844) (lf 52232775720983) (lf 52232775720983)) (lf 2105591)) (node (node (lf 1543675923) (lf 1135033558995271782) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 140752723230734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 990906279042613296) (lf 123710025195735) (lf 123710025195735)) (lf 3211529)) (node (node (lf 1532059) (lf 1144014372990271540) (lf 1532059) (lf 1532059)) (node (lf 1564859) (lf 124807187660848) (lf 1564859) (lf 1564859)) (lf 135805189808295) (lf 3522875)) (node (node (lf 1319065) (lf 139650459598906) (lf 1319065) (lf 1319065)) (node (lf 6107537483) (lf 1152999579327774732) (lf 6107537483) (lf 6107537483)) (lf 1657386792662171728) (lf 3457383))) (node (node (node (lf 1646737) (lf 123154362794068) (lf 1646737) (lf 1646737)) (node (lf 1071961176731369614) (lf 1144039664039788630) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 118211661586583) (lf 7674638252865355120666) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 83418980840614172431630340) (lf 963870381587218476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 103364160151574) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315872) (lf 140750777450566) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227925)) (node (node (lf 14832328845) (lf 8265123228703135580212) (lf 14832328845) (lf 14832328845)) (node (lf 97322144410151951708749891) (lf 1022421581366280248) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 893027) (lf 3227975)) (node (node (lf 24741763391523) (lf 9298140900131284402234) (lf 24741763391523) (lf 24741763391523)) (node (lf 12249124497688531337228) (lf 140752253452300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 958563) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 126450682658821) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1008923970718318668) (lf 1384489) (lf 1384489)) (node (lf 132506252353737) (lf 1153029266276384782) (lf 132506252353737) (lf 132506252353737)) (lf 1859763)) (node (node (lf 79174300680324) (lf 1008926172358901850) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282405043) (lf 1144052858850607200) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 1153012775078117412) (lf 14564384969) (lf 14564384969)) (lf 9335178535360133824700)) (node (node (lf 2214797335) (lf 119852807913516) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 103364831240224) (lf 12416639145) (lf 12416639145)) (node (lf 9445746397716005191840) (lf 990906280519008326) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178789)) (node (node (lf 12819112091) (lf 981884780365381686) (lf 12819112091) (lf 12819112091)) (node (lf 6912925767) (lf 17181409379) (lf 6912925767) (lf 6912925767)) (lf 1859755) (lf 3490135))) (node (node (node (lf 122887) (lf 981884783385329718) (lf 122887) (lf 122887)) (node (lf 1515689) (lf 139654889177164) (lf 1515689) (lf 1515689)) (node (lf 14698569875) (lf 6789194534027151147028) (lf 14698569875) (lf 14698569875)) (lf 7986798647)) (node (node (lf 9731956877) (lf 139653009899527) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 1022424876948422668) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 140752253665318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952545)) (node (node (lf 14563942553) (lf 1135030259721961516) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1022424878559035428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906676933) (lf 3473717)) (node (node (lf 14966841495) (lf 9298185933928534933558) (lf 14966841495) (lf 14966841495)) (node (lf 13490512069) (lf 1022439175163199568) (lf 13490512069) (lf 13490512069)) (lf 16980517101) (lf 3473761))) (node (node (node (lf 598057) (lf 123154362794060) (lf 598057) (lf 598057)) (node (lf 11879669927) (lf 1135039055815114836) (lf 11879669927) (lf 11879669927)) (node (lf 65427317907479) (lf 7674593214670058078230) (lf 65427317907479) (lf 65427317907479)) (lf 16577667257)) (node (node (lf 10403094675) (lf 1135039056419192944) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 1022418280415428628) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114603743) (lf 140752253747248) (lf 17114603743) (lf 17114603743)) (lf 3326217)) (node (node (lf 14698373275) (lf 1008905279020564532) (lf 14698373275) (lf 14698373275)) (node (lf 17114325175) (lf 936845486160740400) (lf 17114325175) (lf 17114325175)) (lf 15504023721) (lf 3440961)) (node (node (lf 15100813457) (lf 1080966172667183162) (lf 15100813457) (lf 15100813457)) (node (lf 6107521091) (lf 6493974566855176880140) (lf 6107521091) (lf 6107521091)) (lf 1657386792661942320) (lf 3457387))) (node (node (node (lf 7379454317793767374980) (lf 138547391594580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288703017) (lf 1144046261109653590) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061571270) (lf 1153035864151556122) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 12147957909) (lf 1135007169977434156) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 1022439171270885398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490653) (lf 140751448539216) (lf 141302345490653) (lf 141302345490653)) (lf 3162391)) (node (node (lf 14832378005) (lf 8486529193584326639668) (lf 14832378005) (lf 14832378005)) (node (lf 13624729795) (lf 124809335210040) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3391821)) (node (node (lf 88255274414891845003001860) (lf 9298167921729048674362) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6376005647) (lf 8191029986742780477454) (lf 6376005647) (lf 6376005647)) (lf 974931) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 1026919682161262724) (lf 9298194943326812946490) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879004368910) (lf 1153012773601722382) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 2056437)) (node (node (lf 10403029131) (lf 17046757460) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 1144039664308224090) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 7674638256163890004000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436586065756268)) (node (node (lf 84023517546404981246148614) (lf 981886979388424236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1022418280818081818) (lf 1515577) (lf 1515577)) (node (lf 123709890961617) (lf 990906279982137406) (lf 123709890961617) (lf 123709890961617)) (lf 3326231)) (node (node (lf 14832279693) (lf 1144046258827952180) (lf 14832279693) (lf 14832279693)) (node (lf 46734412161093) (lf 107764756799556) (lf 46734412161093) (lf 46734412161093)) (lf 109412288176133264657432618) (lf 3408207))) (node (node (node (lf 1597587) (lf 819754097153851444) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 1080983764853276748) (lf 3825541157) (lf 3825541157)) (node (lf 131956429430928) (lf 1153035863346249742) (lf 131956429430928) (lf 131956429430928)) (lf 8389566517)) (node (node (lf 1187857) (lf 1135026961925505114) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9298240003512342544486) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 999902482375884836) (lf 1794139) (lf 1794139)) (lf 9445881521099197104318)) (node (node (lf 5972893717) (lf 981902372551442476) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1022431475360464928) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 140752253927494) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 12819112079) (lf 9298122883533751631926) (lf 12819112079) (lf 12819112079)) (node (lf 1035937878814244998) (lf 140752723673156) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584194661) (lf 3293529))) (node (node (node (lf 1237127) (lf 139650191646774) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 1008926169741606996) (lf 3959775243) (lf 3959775243)) (node (lf 12544308436063486623812) (lf 1153022669609173012) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023607)) (node (node (lf 11879456909) (lf 139653278367749) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 140754333827084) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980386013) (lf 891816092124102704) (lf 16980386013) (lf 16980386013)) (lf 3260675)) (node (node (lf 50031738707979) (lf 139653412601900) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 140754334023716) (lf 16980091067) (lf 16980091067)) (lf 1892455) (lf 3227961)) (node (node (lf 999903581619568782) (lf 1144052856032034870) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14564270277) (lf 140752723837016) (lf 14564270277) (lf 14564270277)) (lf 16175194343) (lf 3424613))) (node (node (node (lf 1646727) (lf 17046741068) (lf 1646727) (lf 1646727)) (node (lf 12819243151) (lf 9298140915524447191126) (lf 12819243151) (lf 12819243151)) (node (lf 119311441748119) (lf 7674701301061115166742) (lf 119311441748119) (lf 119311441748119)) (lf 2007225)) (node (node (lf 14161207443) (lf 139654889250940) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1022435872601735188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1144037465621479638) (lf 1153025970560024632) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326221)) (node (node (lf 14698373275) (lf 1008905279020630068) (lf 14698373275) (lf 14698373275)) (node (lf 4228259873) (lf 1130525564072607792) (lf 4228259873) (lf 4228259873)) (lf 16175112393) (lf 3178821)) (node (node (lf 87650737709102135901454371) (lf 8855401027962940342330) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 44535388921869) (lf 1153022669072302092) (lf 44535388921869) (lf 44535388921869)) (lf 16175177937) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 10846928731713944436742) (lf 1144052856300470330) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7584096337) (lf 1153022669206519822) (lf 7584096337) (lf 7584096337)) (lf 2056439)) (node (node (lf 13624270987) (lf 1026938371845161046) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 9298239996915272777818) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 140750106132512) (lf 53332287348809) (lf 53332287348809)) (lf 208915598835820)) (node (node (lf 12282159251) (lf 119852807847980) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 1022431474957811738) (lf 3825655833) (lf 3825655833)) (node (lf 123709890896033) (lf 1153043563148984382) (lf 123709890896033) (lf 123709890896033)) (lf 3277083)) (node (node (lf 990879889287708812) (lf 8412553067204515938358) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926681115941660810297348) (lf 124808529936464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941707) (lf 3260753))) (node (node (node (lf 172037) (lf 1035926877187244037) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 1135030259721961548) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 140752253468686) (lf 5839167571) (lf 5839167571)) (lf 2072821)) (node (node (lf 5435957263) (lf 1035951066443415557) (lf 5435957263) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 16845865059) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696388194831515674) (lf 1153029267752779812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304359002337)) (node (node (lf 10268893333) (lf 139652338729004) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 140752723378208) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 1153040265822011472) (lf 1892579) (lf 1892579)) (lf 3391789)) (node (node (lf 12819062935) (lf 9298140897932261146678) (lf 12819062935) (lf 12819062935)) (node (lf 1646665) (lf 140752723689542) (lf 1646665) (lf 1646665)) (lf 8389501029) (lf 3440987))) (node (node (node (lf 335879) (lf 981886982408585274) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 1135026961187029076) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587159) (lf 8191291198819703324692) (lf 48934106587159) (lf 48934106587159)) (lf 16577781975)) (node (node (lf 14027202705) (lf 1080990361923141637) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1022424877082640398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338139) (lf 1153025970023153712) (lf 6510338139) (lf 6510338139)) (lf 3547567)) (node (node (lf 1270064576834265098) (lf 819754093865517108) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 140752723427366) (lf 4228341815) (lf 4228341815)) (lf 16040911047) (lf 3440955)) (node (node (lf 6509830169) (lf 1035930175722324026) (lf 6509830169) (lf 6509830169)) (node (lf 1777865) (lf 17181925596) (lf 1777865) (lf 1777865)) (lf 1958119) (lf 3359079))) (node (node (node (lf 1646725) (lf 117656804573268) (lf 1646725) (lf 1646725)) (node (lf 855780697633505422) (lf 1144037465016500310) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 119311441649815) (lf 1153040261929697302) (lf 119311441649815) (lf 119311441649815)) (lf 17248755897)) (node (node (lf 46732801155093) (lf 98961684070444) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 1022405086409916438) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 936853188714823742) (lf 53332689952801) (lf 53332689952801)) (lf 3293455)) (node (node (lf 10403094669) (lf 8043744285419708792884) (lf 10403094669) (lf 10403094669)) (node (lf 175926021586976) (lf 140754334122032) (lf 175926021586976) (lf 175926021586976)) (lf 1974441) (lf 3293509)) (node (node (lf 12013854883) (lf 8412697184591615311930) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 990906276626694156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16174948529) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 8926167047) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 131948912214092) (lf 12282290339) (lf 12282290339)) (node (lf 62127843418129) (lf 7305793436785970806798) (lf 62127843418129) (lf 62127843418129)) (lf 2056419)) (node (node (lf 9887652990688889487364) (lf 139652338728965) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 1144040764222521440) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438467608) (lf 1153040262600785952) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345131196)) (node (node (lf 7896026202252887867526) (lf 138546787221548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 1022407286104293408) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345375905) (lf 1153035866970128452) (lf 141302345375905) (lf 141302345375905)) (lf 3244321)) (node (node (lf 990895282853150860) (lf 1026920777310109750) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125357547602052) (lf 15235514556) (lf 125357547602052) (lf 125357547602052)) (lf 1958091) (lf 3490133))) (node (node (node (lf 1220741) (lf 139650057429044) (lf 1220741) (lf 1220741)) (node (lf 1384613) (lf 139653412601932) (lf 1384613) (lf 1384613)) (node (lf 14430134467) (lf 6789122476433113088020) (lf 14430134467) (lf 14430134467)) (lf 16980549813)) (node (node (lf 3288604689) (lf 1135030260326170720) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 1022418279878557708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610245066907) (lf 7674674288259443916838) (lf 122610245066907) (lf 122610245066907)) (lf 17249050865)) (node (node (lf 12416393365) (lf 139652607197228) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1022418281489170468) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604257418382426180) (lf 140752254074968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309873)) (node (node (lf 14966841499) (lf 1144037462869016630) (lf 14966841499) (lf 14966841499)) (node (lf 5436416069) (lf 120960238510160) (lf 5436416069) (lf 5436416069)) (lf 8389500973) (lf 3318163))) (node (node (node (lf 335889) (lf 139650460065850) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 139653009899604) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1153006177068728342) (lf 48934106488855) (lf 48934106488855)) (lf 17249001657)) (node (node (lf 1812111379) (lf 139653412601861) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 140754333843470) (lf 1499191) (lf 1499191)) (node (lf 140202833862875) (lf 8191291214212866113584) (lf 140202833862875) (lf 140202833862875)) (lf 3227913)) (node (node (lf 1794203) (lf 837768492375031860) (lf 1794203) (lf 1794203)) (node (lf 17114325179) (lf 1022421580829409328) (lf 17114325179) (lf 17114325179)) (lf 9076870067985174806694) (lf 3350935)) (node (node (lf 1319057) (lf 981886979388637242) (lf 1319057) (lf 1319057)) (node (lf 614467) (lf 5903624713299868942348) (lf 614467) (lf 614467)) (lf 1657386792662171696) (lf 3359083))) (node (node (node (lf 1384601) (lf 126450682986501) (lf 1384601) (lf 1384601)) (node (lf 1071961176731336846) (lf 9298194958719975735382) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609976533143) (lf 1153018271965249562) (lf 122609976533143) (lf 122609976533143)) (lf 1024123)) (node (node (lf 10182981059645284720644) (lf 981884780365135916) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 124807187447830) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 972891881338503248) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277077)) (node (node (lf 14832607387) (lf 1144034164199866420) (lf 14832607387) (lf 14832607387)) (node (lf 13356277955) (lf 1022424879901212728) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 3260743)) (node (node (lf 55528894341157) (lf 1144034164602519610) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005703) (lf 1153043559793541132) (lf 6376005703) (lf 6376005703)) (lf 958547) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 17046011909) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 1080981565829988428) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353681) (lf 990900779202691086) (lf 132506252353681) (lf 132506252353681)) (lf 1728691)) (node (node (lf 1171471) (lf 1035947767908483077) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1144040764490956900) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 7674638258362913259556) (lf 14564384921) (lf 14564384921)) (lf 141304358756543)) (node (node (lf 3825410071) (lf 123151745450028) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 124807187529760) (lf 12416639129) (lf 12416639129)) (node (lf 9445746397716005126304) (lf 8191291226307494019142) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195173)) (node (node (lf 14966595739) (lf 1008906378532257846) (lf 14966595739) (lf 14966595739)) (node (lf 98531217821732469624815622) (lf 17181728956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056363) (lf 3178841))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 981902372551442516) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 7010555462912068419604) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986667575)) (node (node (lf 10805715087) (lf 139653010219104) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 1022431474018287628) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 7674674293757002055728) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1157564759124345056)) (node (node (lf 14564139161) (lf 139653009899564) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1022431475628900388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676901) (lf 3522869)) (node (node (lf 14966841487) (lf 1144039661892304950) (lf 14966841487) (lf 14966841487)) (node (lf 14027399367) (lf 140752723771472) (lf 14027399367) (lf 14027399367)) (lf 16980484325) (lf 3490145))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864652) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243179) (lf 139654083772500) (lf 12819243179) (lf 12819243179)) (node (lf 103367511432038939215151174) (lf 1153018271696814102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105589)) (node (node (lf 12013707411) (lf 1135039056553410672) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 103364025933844) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 1153043562209460272) (lf 140202699612375) (lf 140202699612375)) (lf 3178765)) (node (node (lf 12550627475) (lf 1035926877187440692) (lf 12550627475) (lf 12550627475)) (node (lf 17114325175) (lf 1022431476434206768) (lf 17114325175) (lf 17114325175)) (lf 1974503) (lf 3473729)) (node (node (lf 15100813465) (lf 1135009369000935482) (lf 15100813465) (lf 15100813465)) (node (lf 6107521035) (lf 7674566187574735667212) (lf 6107521035) (lf 6107521035)) (lf 1657386792527724592) (lf 3506539))) (node (node (node (lf 1006739467) (lf 138547525812308) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 1144052858179518550) (lf 7583703085) (lf 7583703085)) (node (lf 8191327264458147414166) (lf 140752253567002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 810731505810817156) (lf 139650190983212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 140752723296278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212065) (lf 140751985410136) (lf 123710025212065) (lf 123710025212065)) (lf 3211543)) (node (node (lf 12684894349) (lf 8855464075059188760628) (lf 12684894349) (lf 12684894349)) (node (lf 14161600707) (lf 140752723574840) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 3440973)) (node (node (lf 125906229436579) (lf 1144037463137452090) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375923727) (lf 1153003977508569102) (lf 6375923727) (lf 6375923727)) (lf 811091) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1026919682362613892) (lf 1144040761672384570) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1712209) (lf 846773496498749454) (lf 1712209) (lf 1712209)) (lf 2007267)) (node (node (lf 11476770955) (lf 981902375437156438) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 8855473103149164445786) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1153018272367902752) (lf 1777753) (lf 1777753)) (lf 208915598884980)) (node (node (lf 12282175639) (lf 1035930175722176556) (lf 12282175639) (lf 12282175639)) (node (lf 3825655861) (lf 103364428587034) (lf 3825655861) (lf 3825655861)) (node (lf 141302345474265) (lf 1153035866567475262) (lf 141302345474265) (lf 141302345474265)) (lf 3162395)) (node (node (lf 14832607381) (lf 1144052855897817140) (lf 14832607381) (lf 14832607381)) (node (lf 55531042086981) (lf 124807724630084) (lf 55531042086981) (lf 55531042086981)) (lf 1958125) (lf 3440975))) (node (node (node (lf 1597603) (lf 837768495663366196) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1135026961187029068) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898621072) (lf 8191327224318187470862) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 7852564565)) (node (node (lf 1140973581) (lf 139652607549530) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 1144046262183395430) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 140750106165284) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9408965512754617893054)) (node (node (lf 3825475609) (lf 1008923970718318636) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115755) (lf 1022435873407041568) (lf 34638576115755) (lf 34638576115755)) (node (lf 811075) (lf 1153043563685855302) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 14966595727) (lf 1144031965310795830) (lf 14966595727) (lf 14966595727)) (node (lf 8486466154191170060422) (lf 140754334285892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389533805) (lf 3342681))) (node (node (node (lf 1368199) (lf 102263641702458) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 1026940568519524436) (lf 1400995) (lf 1400995)) (node (lf 12544308436063486623764) (lf 140750106034196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783975)) (node (node (lf 14026940557) (lf 139653278638180) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1022413881966198798) (lf 101716973625493) (lf 101716973625493)) (node (lf 138553499295962) (lf 936852088397889584) (lf 138553499295962) (lf 138553499295962)) (lf 3326211)) (node (node (lf 1270046982567772170) (lf 1135039055815114796) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091061) (lf 103365233893414) (lf 16980091061) (lf 16980091061)) (lf 13208400242012121219142) (lf 3277113)) (node (node (lf 999903581619536014) (lf 981886979388571706) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1646789) (lf 140754334449752) (lf 1646789) (lf 1646789)) (lf 17114734831) (lf 3457381))) (node (node (node (lf 1187973) (lf 17046274055) (lf 1187973) (lf 1187973)) (node (lf 16040583345) (lf 1144034166481567830) (lf 16040583345) (lf 16040583345)) (node (lf 122610110881991) (lf 8191246163922941165590) (lf 122610110881991) (lf 122610110881991)) (lf 16443449529)) (node (node (lf 7748434236364146507923) (lf 139654889177095) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 124809334915092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 1153035866164822072) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 10805797013) (lf 1026919677798547508) (lf 10805797013) (lf 10805797013)) (node (lf 3825606689) (lf 140749300326448) (lf 3825606689) (lf 3825606689)) (lf 1876169) (lf 3195205)) (node (node (lf 11208532131) (lf 9298122885732774887482) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 999902480765272076) (lf 42336231399437) (lf 42336231399437)) (lf 132507057660081) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 117653516222540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843418185) (lf 999902480899489806) (lf 62127843418185) (lf 62127843418185)) (lf 2023651)) (node (node (lf 7453250302387237781643) (lf 1080981567373705302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1144046261378089050) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 1153025968949411872) (lf 53332287332425) (lf 53332287332425)) (lf 141304224522429)) (node (node (lf 14429642899) (lf 123151745384492) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 1022435873004388378) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 7674737355146901635140) (lf 141302345474209) (lf 141302345474209)) (lf 3293467)) (node (node (lf 990895282853200020) (lf 1144016572147777590) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 109964384813188) (lf 118759873077336) (lf 109964384813188) (lf 109964384813188)) (lf 1941675) (lf 3375445))) (node (node (node (lf 303109) (lf 139650056749061) (lf 303109) (lf 303109)) (node (lf 1384615) (lf 139653009899596) (lf 1384615) (lf 1384615)) (node (lf 6107603027) (lf 1153043559927758862) (lf 6107603027) (lf 6107603027)) (lf 2007269)) (node (node (lf 2214731789) (lf 1035951068658057312) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1022405085738827788) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 1153035864822644772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067249)) (node (node (lf 10805780631) (lf 1008926169741606956) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 140754333990944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859779) (lf 999920077514719312) (lf 1859779) (lf 1859779)) (lf 3440941)) (node (node (lf 14966546583) (lf 1144034164334084150) (lf 14966546583) (lf 14966546583)) (node (lf 4899528773) (lf 140754334302278) (lf 4899528773) (lf 4899528773)) (lf 7315693645) (lf 3473755))) (node (node (node (lf 598023) (lf 1008908580172857402) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 139652607197268) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 1153035863748902932) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943)) (node (node (lf 7674638256168252850316) (lf 1080990363466727526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 1022425976594284558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338135) (lf 1153029268558086192) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 1269907) (lf 8412535051706494795828) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 1022418282294476848) (lf 12819325111) (lf 12819325111)) (lf 16577781927) (lf 3473723)) (node (node (lf 6509830161) (lf 1080966172667117626) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 140752723886174) (lf 1663051) (lf 1663051)) (lf 2089199) (lf 3408231))) (node (node (node (lf 1253521) (lf 119855693643860) (lf 1253521) (lf 1253521)) (node (lf 1071961176731369638) (lf 8486529212276024311894) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 135804250415255) (lf 140752253534230) (lf 135804250415255) (lf 135804250415255)) (lf 1777849)) (node (node (lf 10182836929063844724740) (lf 139650056749100) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 1022408384944848918) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287299617) (lf 140750240579646) (lf 53332287299617) (lf 53332287299617)) (lf 3178773)) (node (node (lf 12684845205) (lf 8412679166894570913844) (lf 12684845205) (lf 12684845205)) (node (lf 175925618933792) (lf 103366441852984) (lf 175925618933792) (lf 175925618933792)) (lf 1080990369708572840) (lf 3342661)) (node (node (lf 8338730055520019054755) (lf 8486484160886587736122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 1153035863212032012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303419117745) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 126452897726469) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 138546787287116) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 7674728318260832927758) (lf 62128917192777) (lf 62128917192777)) (lf 2056403)) (node (node (lf 9887797105876965343236) (lf 139652339130454) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 9298240000213807661152) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210304249880) (lf 140752253616160) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 17046274092) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1022413883174158368) (lf 101717107974297) (lf 101717107974297)) (node (lf 9445746397716005191888) (lf 140752253911108) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277089)) (node (node (lf 10805797015) (lf 1080963973643862070) (lf 10805797015) (lf 10805797015)) (node (lf 125357748953220) (lf 122058407960670) (lf 125357748953220) (lf 125357748953220)) (lf 1958059) (lf 3424599))) (node (node (node (lf 1351813) (lf 100064618446902) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 1135039055815114828) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 8191075026037589147668) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 5436088337) (lf 1135030260460388448) (lf 5436088337) (lf 5436088337)) (node (lf 11363716797751741530132) (lf 103363489062924) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675210) (lf 140750106181670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050849)) (node (node (lf 14563877013) (lf 1026943867054456876) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 103365099675684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134604257418382426148) (lf 1153043564893814872) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375413)) (node (node (lf 12819030159) (lf 8486529194683838267446) (lf 12819030159) (lf 12819030159)) (node (lf 5973286981) (lf 124809335406672) (lf 5973286981) (lf 5973286981)) (lf 7315497005) (lf 3375457))) (node (node (node (lf 598033) (lf 139650460082234) (lf 598033) (lf 598033)) (node (lf 11068532859376786292772) (lf 139653278367828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641470487) (lf 6789122477532624715798) (lf 52232641470487) (lf 52232641470487)) (lf 2023641)) (node (node (lf 1812127763) (lf 139653412855910) (lf 1812127763) (lf 1812127763)) (node (lf 31339772796951) (lf 1022405086275698708) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101321435) (lf 1153035865627951152) (lf 15101321435) (lf 15101321435)) (lf 3260681)) (node (node (lf 12550627475) (lf 8043618184630142189620) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 1022424879364341808) (lf 17114325179) (lf 17114325179)) (lf 16175128805) (lf 3375425)) (node (node (lf 1843361) (lf 1008908577555513402) (lf 1843361) (lf 1843361)) (node (lf 745547) (lf 7231790286609372577804) (lf 745547) (lf 745547)) (lf 13577312605488510795824) (lf 3391851))) (node (node (node (lf 1646745) (lf 131950321729620) (lf 1646745) (lf 1646745)) (node (lf 1071961176328683662) (lf 1144040763551432790) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 135804653068439) (lf 140750106083354) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 99516071190675) (lf 1008906378532012076) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 1022425977131155478) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025212121) (lf 120960239239248) (lf 123710025212121) (lf 123710025212121)) (lf 3293461)) (node (node (lf 10805747853) (lf 8855446060660679245876) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 1022431476971077688) (lf 13624713411) (lf 13624713411)) (lf 892971) (lf 3342663)) (node (node (lf 88253503491431971867082756) (lf 8486511182484352008250) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399631) (lf 8191020979543525720078) (lf 5436399631) (lf 5436399631)) (lf 958515) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 17046741036) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1135024762163740748) (lf 3288670247) (lf 3288670247)) (node (lf 131956429430984) (lf 1153030365788028942) (lf 131956429430984) (lf 131956429430984)) (lf 9224480056518695862450)) (node (node (lf 1215980696489771014) (lf 1080983766262743130) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170915) (lf 9298240002412830916708) (lf 12148170915) (lf 12148170915)) (node (lf 15101272265) (lf 990888686051000356) (lf 15101272265) (lf 15101272265)) (lf 9445881521099734106334)) (node (node (lf 5972893719) (lf 125351037141036) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 1022421579755667488) (lf 12416622761) (lf 12416622761)) (node (lf 9445746397715736690848) (lf 1153035867104346182) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227941)) (node (node (lf 10805764239) (lf 1026920777310175286) (lf 10805764239) (lf 10805764239)) (node (lf 118210990497987) (lf 17181925564) (lf 118210990497987) (lf 118210990497987)) (lf 1663147) (lf 3211609))) (node (node (node (lf 319495) (lf 1035927976698888197) (lf 319495) (lf 319495)) (node (lf 3020251171) (lf 1008923970718318676) (lf 3020251171) (lf 3020251171)) (node (lf 48933972369477) (lf 7674638249566820237332) (lf 48933972369477) (lf 48933972369477)) (lf 2089207)) (node (node (lf 11879456911) (lf 1035953265466703877) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 1022435872064864268) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956382669815962) (lf 8191183127821809025072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 1080989262411497516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 1022435873675477028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547813) (lf 3408183)) (node (node (lf 855771900466610318) (lf 1144040761403949110) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14564270279) (lf 140754334384208) (lf 14564270279) (lf 14564270279)) (lf 7584211047) (lf 3514795))) (node (node (node (lf 1187975) (lf 126450682920965) (lf 1187975) (lf 1187975)) (node (lf 11879669903) (lf 139654889177172) (lf 11879669903) (lf 11879669903)) (node (lf 103366625961301253300994070) (lf 7674674279463350894614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248985305)) (node (node (lf 14161191059) (lf 139654083944560) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 124807187431444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070935) (lf 936852088934760504) (lf 14967070935) (lf 14967070935)) (lf 3195149)) (node (node (lf 14698111123) (lf 1080962874132234292) (lf 14698111123) (lf 14698111123)) (node (lf 2089151) (lf 1022435874480783408) (lf 2089151) (lf 2089151)) (lf 16175128745) (lf 3522881)) (node (node (lf 15100813457) (lf 139650459664442) (lf 15100813457) (lf 15100813457)) (node (lf 14698504387) (lf 1153009474932572172) (lf 14698504387) (lf 14698504387)) (lf 16175194321) (lf 3285391))) (node (node (node (lf 1812045835) (lf 17046339589) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 8855446081551400173658) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 1153011675298037792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056411)) (node (node (lf 1237015) (lf 102259682132012) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 140754333909014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 17181671612) (lf 123710025179345) (lf 123710025179345)) (lf 3227927)) (node (node (lf 14832377997) (lf 1144039661758087220) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 140754334187576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811083) (lf 3457357)) (node (node (lf 810740302977712260) (lf 8486529196882861523002) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12322920488879407054918) (lf 1153006176531857422) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 811059) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183429a46d58ff21b5402e461780ba389c0fb460d8d0a18163e287fb100d164e302860d0ad615b42c98b450be238ac70d855d0ba22efc59780b717a219c45e383b9025213bc30b83a916fe2ebc05f804100f636540988aeb1c9a2bfa30bcbbf178e0ee430b860d089612543d087f90f1610645628b7f090202fc5d3c13100f52b166d28ba707d22b145e68189173d2f465df8e51093a01ec05f8ad516fe0fec2338bd09ca32efc33f867d07522dfc5d780bf07ea01ec5e884a109c9393e71884949c37388c70d86709c9b034c22a8495020638fe3ce86fb8ffa1bea70dc1391c3538ae021804916fd1fbe40287ef0c052dfe5df8baf07ee2b525a2c85d0ad638ac306860516fe19c42f6855d0ada14cc5b68bc71c7e01ec6ca8117064204e4098831d15d62cbc57f802d01a602d401e8e4d0432368c0138b450726088c5d383b708861b5e36b805c9c9b00f45b680b50b3a164c138826f037a2f4422984eb1c8e38b60e88e2d0dfd392e72580f10f3e1bc63ff86f09c5710747154e4b876e125a724ce250da52dfe2f6866f1c96032c5bf8e4916d9392e33785ed0ada2dfc5b68e3f00f604ec724c367165d38fe2c980430b3a38fa723c0d30205391626684d114d91b7e2678a66829b053436f4e43883a01ea720c0431c7f011c1384e3d818209ca71dc34d13891d063fd87409c7318a471bc7fb0fe2180a71ac7f90f4138ce38886e78ffa1b9a718c7a11c5b1fe438a4e258ffe1b7a711c13b1c37032403d48c1819601ea42ecb9f1c4a18143068e230aba15ac2b686710ac6164c5bf8e1b1c5a17c442e84991c55217642e84a31c6201ec6c288c1111a0e6c5d74e31977e02fc56a8bcd09ee0fec5e84e2f8dbe1ffc37e4e2d8bda0d9c5b64e1b8c0a18347118e1b0ce138ae5e6867f098d38a61c084449c4f1c743694e238cde15ac2b18e229c4b2cbc0c08bcc9c472f1c7118bcd030e2bac2218ba7072f00e41cb4e238cfa295a36bc6d701e21f7c37a4da780ba369c3d1485d977e00e40198ba7158a0fa442e4e21808609da38fc7f90e3d387e46388cb00f53876060807a9c3719fc25084c71799386609e807a9c2f09041984e158b9209ca709c43306fa0e8a702c67f097612e42ca8e049bab19f42e78dd48ea71d4c3b087b29c2319f432385cb0d41109621287a89c1f090412181f68f2f1fec3cb47d78b82102c2c287d707fd3836066807a9c171d843a947d38fd21f4a704cd691001381e2ea827904dd381630886a69b6b19e41a68db49c0710c426584a69c0303342148079051137fe1cd8bac9bfb20143dc4dfb90021e0e40787829b7314946dc45478736151a6fcc3c700f537de3408d47067a352415482ab1b991c1e3fe87069beb369c02e4d478d02167c126824f1a8d1d160e883130e2a1fe43a247d78fae20143c2472b820e01ea367c6cf0e551f6e3ed85849be7171c34f4df18b9209ba6e5c6810c3a0aa41558dcb097d37b63408ded097137be34084c102b612ec25c859f1bdb187419f46c98d92200a6f5c40b0bb137a612485a09bcf054c6f04de5901e1ea2352c5c70d49378e40188050eb11ef621287828d971b2c3de4de18d020a8c1a883389bbf1a041ab86a69bbb1a041a9833e9bb71a040b28dc49bb31944089830289071f842ec447d8906184423e454b8a4a152a6ebc5b30d1b188c3464dd586aa1a826e9c35b0d411f5636787d50b09374626c851e9b9f1614400880f0fa91ec636587b08f5720143d54dcd87c2372e1ef80289b9309f42ea4dc78a5e14c40144dc58866137c25f477f8fd21dfa6e1c803100a1f8a6e0c27d0bb136fe3408dac9b7b09241394dbb8ca2044c17e47d18ff61f426a8cd510b0936e61cd854a9b6f16143d787e90fb536d6148832c9b6710b422e4db18866194426f8113090936be25383ef0ef31ea440787789b5b054c19f4dab8f52203c4004da981b203f26d3c7df0dad36961ba83a49b4700dc11481e70405368617683229b3f1bc40a6c7ff0e25052e21984b881bf0534004814a81bb037c06e861e9b3b0a7419b4d9b85360bf26a1c64f1a853666309861d08f5365e23184690c3d365601a813500f5361e2a883c11b0d364e0f3820103fe18dc1674d9183ce08026c7c631059d0e46295852f072136361bd83a29b1700cc04d4d87808e361a6c4c047045a01ea6c3c219004e0e9a6c2c049078201ea61bcc390d3a30da6c1c3231b0318c41694d7f82ee05f4169471d8ffe1c726bec229008e079c10c47718ffa1dc2345c6cf10021a2a6bdc67b0b7a18cc34a4d79879601ea6bbcd770d16200436787490fda0cb42c086029aef15cc2bb8603065a35d63f887fb0e9935ce03784a29ae31e042c286cb0fb935be216848908b935b60af8163005135ae219867f097e0f7c1d24d69901e1d22212c80f0f6d107e20f80730849359e08981c89acb10241e883ee9a8b351425f4d558a4618a42d88d549ac70c1c1b54d61822611fa6afc29d05a535760e182650381356e24484f08ebf1bfc3fc86ea8d9b1b343af4d598d1215dc1964d578c4a16d4342474b900a1d2a6aac1f50a71354e20484f09aa320143eb4d4f8cee10bc2534d4d86ea0eec31783929a9716d43444d49897a187419e4d47897a351621c843b0051350e29685cd042e15526a0c37b075534fe32586a69a7b133c1e8839b07fd34ee03780750511) (q (ReplayFast.packedGroup 6 0x16d43424e79870e12242168627088939de08286fb0d8d39d626286969ce716343494e718b9e39be31f869e9cdb0f4c3ed4425884a13ca723c5351c2f11143ca87c89c1f16cc3424e039b561a1a3fbc4090fed374e2d98d931b5f36ac3424dad8f121eba6d0c6cb09e1364e2188d6b87a6129a6b0c231040d356611c856e9a970f5c2534d49888a1e443d64d45870e14d23c3c7870f2e117269ec3d31a9d1fc631487f08faf0f443eb485d8cee36ba40cc6751aed203e33a8d58900b01846d647ff8cfe35123fec0371b25151e31c85468ff701246b547f98d0235223fbc5c31a791fd63288d608fe7184440c47ed8cfa374a3f4c03d1c8d1f9e33e885c8fbf00bc70747dd8cf2385a3edc6771c051f6633a8d4a8f9b04c46d047c3818a0a22198c679066114d6291853481df00b407741f9805e07e20fdc02f03f507de01781f6871700c41c5438980620e221c6c031071902560158094812f00ac04b409980560262082c03d0209040e01e8102820300f408040f3805a03ca04fc03b013d083e01f820e842300fc108420d807e0832109c03f042503d601680f481e300b4078439d80820e722a4c5250a911cb6402872c8ef720143bd47bf900a1f0a36dc80f0db51e3640787cc8d8b1f7c362476b8fbe1daa371c7df0dc51dd63ef878c8ee71f7c3ba46c38ff21b0a3b4c7f90ed11c9e3fc87268dff1fe437f46f38ff21bca3b0c7f90ee51cf63b0873c8e671d8439943738f7e0dca3cdc7bf0f351e563df87948f031efc3c047c58fd21f6a3dac7e90fcd1ce63fd87388f231fec3c8476f8ff61f123aac7550edd1e9e3aa87a68eef1d543bb47358f6a1cd2394c7b50e511c863da87208d831ffc36047678ffe1d9a384c7ff0e111afe3fe86be8e471ff439146038fee180a3b1c7f50c051c663f986028db71fb430145858fba161236cc7d90b090dce3b1837283cb1c640f2405d8db60172369c6d900b91b46369805c8d8f1b4402e400f8d8e003a362c6c5001d1b0e361800e8d831b04007432d8cf20cb2197c679065d0cce33c83328d1319d434444ab8cee12aa257c677095d129e33b84a6895319dc25444ad8cee12b229bc5230a6d14e6291853886f701241bd47a18cfa1e82562c67d1589164e33d85929c27012470946a58cfa1a926f9c67d1be536a601a8da89b4b01246d24dc58cfe37120a5c67f029536763408d9c9b1b01246c64d91845236426c3c22f1b0d39ae0638d8a8433011c10c43a780920e9a1d5c04907550e9602483a4874701241d143a980920ea26a0c0491a811a8e33e86a28d4319f4350469f8cfa1a7a353c67d0d4d34fe33e8d3e840300dc10044bb8cfe12ea25cc67f09710cfe340833e897f19fc25f44b78cfe12da25ec67f09791a5e33d869683df14c40f7437f8a5e0dfa2aac52d0aa90456022811481fb00d407e41ff806e07fa103c037040d080e01b8202840b00dc102438f80720e3a1cac03907290e4e01c8392866f1a0419b43398d020ce219dc68106750cf6340833c9aaf19d46ab45438a56150a34dc67b0d351a6633d86988d2b19ec34a46938cf61a4a72bc6751cad20ae01b882a872300e41c84d4d8072353235fc6bf001d39a604685a09ccf0e9c297837d0c3d399630f80e71cbd398e2cd824f049a187c21bc435086e00a2730cc8d19f613bc67e4e5f8b36397a220c1250062110272fc599011e371a72ec2fb03760bfa72dcc8d19c20d9c665409b832a063c042809a86f70dec1d24e598b6207d412b4e578cee2a42626cc4d1cab012423e4dfd87a210242014ceb99d60d9c64c4d6189b235825fbc31d17ed3756321847f0c1219c26d6c109093a36b2626c64308fa313423f4dad8c8611f423f83bd189b0df41d24c4b826604c43384bf7863601ea415c0630032080a413cc4d17ee0fdc6254825808a011c18148038c8a0c7408382fc8d1719d434547499bfa200a367c6cf0e91206630484650ce11fc629187c10a6d1ea631085ad0d0b19d434247a18c7e2b12169c7a905a61fc42b1859310322d143d086750ac62154463881f108616b43108dac9033172433a882b104e206441885ad0c4218fc6e988251b5b1a2c5df42d38fe20b4c5e3c63f1ba91fc6157806900d6164c5e383490fe20c8c72a47f18b92158c3228dd30fe1328e39d87318fd21cc23f8c8c7006e1fc440f4bc78b2609245e383531946184c6d64ca38ac637544638dd500d20abc03583231945395601a80371ca7329c62382b119c1328e01b8843103e0c1c0fa8ca2978f09242c98bc69ca30f5c6a74e4d806a00dc725cadf16720ac45b84e49868200d401b86311abd0b4e01a8037106218c41694e2b8e0e051a343c6750d0d1fc60fa8ca68f131fa43c4468b8d161d22220c4431c9510fe31385b10a4619e45df82910e921d3440787fb0f821fc429a8603088210fc5724d7583ea35d2713c2ad0c3d2d163188b4485a70a741a082d29aeb16c42918629051a0c1c29b8bd1856a1f1e3e387e90e752f1e151834f1b592efe1208db48e5f1f143fd872e975f165c2f84b7f9aea180a5a2c035006e0a6c18c82d0965f07d459c4aff9c920172575c38719592b162e386a090bb138c6f947a98b2623943d0c63f0b8e0d7c350478b9ad21d5a306c7a9101e1edc278459390ba164c33e886511ca19f430688808ce71fa43e3460d8c4216b42918673070e) (ReplayFast.packedGroup 6 0x3ece71280949f632f145de84ef16593ebe307861b06b20bf27d6c52b0a5a0194031856e9eaf2ca45bd836716c5058e063842082bf058c0af8dc69b5308cc1014bab965a2df41b38b6895f72eac5e1845515f5369e11d8322982714ac296807700ea15ba414c6ab1be520561e585ed1e911e2e319869a8ccb0d345df878b06d9001601e800517f9038e6d38490809f04cc2368114800b038c31880e3000a198c6144005994a2fe401f8c05000a0bbc60680e30cca110c0278c1a8ccb00fc60288290562300c2a9c62f1b45013e07180411a9a307a002c0e30082307c0028d4d183500167ab8bf91b52010460f855308da30a423a8c2f0896038c01f8c05088620540028829009e304c2998da318060ac43328c0c809f011427584e91802309409780cb00f636241148c0d0562300a002c443185e112c002804b009e0abc07986f90f4e124427384eb09d230046128fa7819610827abc0e30c6232921c9c375072536a602083c1183d304e003804b009e12441c6876b0f45154e01f8c050082361c60f40e3807e30140208c1f15aa2b4c071813308da0efc6098115004a3d5c2a983a69827011417b82f30aa2399a071cda9180200fc6028041183e3e9c2a8803f180a010460f8ad515a6304c012802301c608647d58079074d304e097803f180a010460f8ad515a604547d581a103da304c10c822b045a302c1b08c0c9f4f00fc6028041183e2b5456982f705e6187c7d5837d075600fc10b8c049b53010460f8ad515a63e9c6d48fab88e611e430f4fa7807e30147d38041183e0bcc0f68fa98aa208627d3c22b045a3e96605836718193e8e38986f101dd36a601f8c050082307c6c382f705de19c2664c22d043132960968da897cf079c0ff4661846a150a32acbe7194a095466445e78caa198430f45e38bce178c2d041c9808a010c0e44fa182ca3e7e6e58165049e0cfa6e5c61d1b95093e2cf824d049e1ffa257c431095d14d61c385349daf16ec1a18ed69f3b07d43014f9b88623e5a2a3c5250a8d12d630e84b1096a351c19f4f999b5612b27cbc6851f2b36ac6a54f938c1a352a7c8ce7b1b8637227c7c28d0c7a1b6a7c6c27d16d13e2e3c688009f1320247c3c7b50ba5372e25f83e11b953e16219847a9bef12d46fb4ddb9bb605942cf833e9f07134c0a54f818d561a527bfc5bf1b913df613e82569b9316ac6e446039e2e0a343014f7b9d4a0e3c1ba847a9ef319cc3d745358a6a0fac7bbc7810f913dd611a82069ee70f1c1cb4f719a963dbe3d8880b0d113db63c583689ed719f43258f698536187a7b3c27d06d13d96120832c8f7f1efc3f14f638e661faa167c2a101f20b3a7b0c6450632366a7afc13709450b4e2b682d300f53d7607180e51eb7198c32b861e9eb304547abc0e501c6187a7aac3af06e203c47a183889ea71c540e8453b8a760e4a2efc5e50bbe16827a8c2c701f918de31b85429e9f1ddc3824f4d88860dc41c44f4b8b961a9a69bc4ef1a6d1b961c487550dc93d2606684289e8f01e403a84a29e8b0f041d44f438eaa1be278fc0d51e3d3d062d38f3f8c4a1a1279ec29b1e293cee31a869a86030894017803d023a37d217cc3010c260be279cc46709453c4605d8f109e6f034c078453f8a0a128a178c53f04050ba617882e90c3d3cd62a083929e6703540784f3188ea0e8a797c6fd1e5b1bc40784f2b81a603c437786fb0fd13ca60fd8f2784221c8c38d46f78e421bda792c2dd03c60842791ce250dd13c060778f0102053c8606b814902061bfc3854f1f80fe02540a487070db93c7630d860f05fd3c6e11882029e3308cc1004f17851a0c1c15a4f158c8a0bea6fcc0391bf13c4e2a083969e23020c6c54f0f887a187a786c0d702013c2e39086d29e1310c42168a4e9e0f039c01441f783c607da77ac2a31de93c1621684469e0703bc780c6f10df93bfe31a8343053a1a542c7833c9dfb0a3475b4efb84923b1277cc6231cf53bde2d78ec89deb0d3c779c249067d3bc61e983f09da719147694eef85460d3c19b4eed842e0c0a775c5b30d110b9e183828d05cd0cde12483369dd30c647704ee78812273a769c6311da53b961c085429dc707d431485369dc30a6c6c74edf8f623b764058edb8c461a1a76cc62f0a853b5e31a86948fdb192c2e787ec9dab18b43384ed3863219c2768c5770d093b3e14d831905993b360fa82b49d7316cc75c4ecb885e12a2764c3870a713b1e1a0829d1d513b161a08d9c86730d0419c4ec39cc60cf2760c64d0c3d3afe2bf84a6866f0cfc0ba83369d7b020c0144ebb851a189475b4eb98b6a244a75bc5250c7638da19cc29d06713ad6218842f14810cbe148832e8c071cf43014eb380de10a2758c29d059d3abe3118e0f1b5634f2756c15b1bed3aae14e861e89e7188c24486870e9213ca754c24906793a9e09c807a9d4b0de41c74ea38c8e172c34f4ea18c5638da74fc79510153a761ba83a29b43383c2048da110153a6e704832e9d3316bc2448627085a0e1c22283eb0efe1e4a74bc4c50d253a5609a83228a2f131428b4e9387121d5402e4e918b7a18cc3494e8f8f621d8a746c3871a913a2e31683cd0ce13a2611d856e9d0f0d0419e4e859a763a0e11b83229d0309cc13a8247043139fe22e87970f5939f6147832e8fe307d43f84ceb99d633726a2c5af1a8935266a48d3c9cf7))) (q (q (ReplayFast.packedGroup 6 0xa21cfc6b1073d42462ca84be8a7336441378277046236621cfc34515560e7c1a0894b15460d2c4c38539138a0a8c3df8aa9042e19ac78a47bf8b4a3dfc3df8ee28a732a8c0fa85a50c4e3c5c39d86730a720e1c51d478d8f1a1f82776c64f1dd90e7e848839ea13b10bc256509b808a010c0e35099819a0a226f6cded0b3e12ea84bca8f212b134453d50939516134453b5091868a423e262878aa11b08bc10c508b878e19821cfc39f06964226124908782a60cea7cfc5ab04b1366605f82888f9f054c841439f86961ac447288e9073e059426b8f9e873f1ac45558e57152242142e089c5085e0d2c1a0898702a6075c315828d073e132426c8a7d0f9e32fe2ac8aa88f9f18f4292839b0f9e1d8c16f879b8f3611821cfc249067e0aac15489c5060e2aac4a5827d11d223940e281c30142028c0148cbf09323664084839f0ad201ea65fca7d022a13440988d3b197d19862a1866103fd42160a98ef48a971f4c2a5508385460d4419f4ddd84923772840cdc920ff1f543f0507d93be0d344d04d9d84923672709c1d703213736123821503dd36366a183c11c26363425e45378b5a188429b42a18c3a0a846e684be9adb135c21cc4c1087235b425c84bb08760f84014443988720f7c25b507b8d6218fc350507983ea09047be4e078b9a085c70350779a8641d61e083a29d5b130475650738e662032721c41b1c8540b61478f648f9f14943e742d38ad60b4a761c6811d853cb60928f2c859304d41644d9f8242367a7b8c4cd1ee1398e3408e629ccf012473347d78b521f5a42ec3d310b9365e3408d96a047035c816500781ae401a746c0d7204537de08d81d0896312c46fb4d49885e35223fec6271d1908a611487fc918301144604ffb82463fea7fec11f1ff941c608d8fc6a0df04840784f4d87663d320f2c52903c90dce2938372a0c304cc8304203846a080a29dc3cb0a75415e1e0905685e308d417842bb84660aea7d4c22f1f5107de10e81f69ea304d47a84f3d86323cf22a3c5c30a8d3cc61de8f30a0db08c41004eb98b4e3ae23f4c1190fd11f9e32487e6a0d708dc3e14005807600121c9c3bb07253d2e1e283908b27191c7a5437b877a0dea2c5c58b0b2536961dd8da49b2300dc6c8505585424152824c63f209141a60ea81d300f5419e48e85b71425419632785549c3308dc70c5063846207fa830c46f02290b963f7873f05c9417e1dc80b90d8d41761de83a883f3078c0fc4f13878e3c4a101c5410405416e01887690daa001c1c450598c8612126bcc2391af1415e2a683a4a0ab0a7c0145053804e0802828c3751fe1413e0608420a09b16cc1e983ea918304bc460504b8c922b12824c6af1be53aae3408eaaa08f173c1af86a0a08b05640abc1571b8d410e1e883ea9b87370c2ec50418c12184433847f388fa190c3f9847aa07f14bc29686190c1e11ec13ac3bd074909b613a859704d940f61a88338a07714942df87d4a0732aa42ac8aa29a4318b434b478b8b7a1e2a613cc271a560fdc690503782921c1c3774f2f81a63cba79bc1191e6d40d63758feea06701f405380969e6b144c79a5031803a362a817c031076a37d2816c0810152046c79084cd200d40ae1df807aa05313bc0e8502380fe00ac05b811b007a1b1c36890230df61c1c7128101020605240a38fd5012e10c45df87531ad5409e32d866701b905360a68096a04b37d43d18494a04702dc276803d204337d480fc71703a140762e8841ea02f009480b4c0787ee301a80dc3c5071d406603f80b315fe402a80bc46d074540567a7839c9e5b124c796879e9f473e8c0e85013878e0e3a2a9c6310aa5404603e809ea01f0dd41dd838ea01b0f14251500b81660fa404b500980fe025a803c11b1c5a040a7ebc23b00f53cbe08c8f2f1fad4016177822d06451e8635787a0a0070efc1d15001846a36127ffc64b0d45365e318829d1b2d0046008801500f53cd61e48fa68f9f1fbc3e7854a85770aec10142c981fa0af4164861e9e6704847994be7878e3cd236bc22917cd0de601686d684d30de41ca425f84be09a42d04ffd88aa040a044c0c70112362a7fdc0d5056203ba718c1d11c6212427fcc11b01ae38b40804d7380e635ca7fbc21d03c607ea795c1191e55367e0e88d9f01e13a761dd8e9c9af303346bc4ff58796108a7f9c031076e37d27f8c3c3071d3fbe040809e9fdb0d945a94feb96a60d9c5b84abd957a13bc55f4fe98116371a586cb0f09de2c327f3c3191b513f9602280471e393e4e2178f92811f028c0474fe39cbe3f860518dc6829f053c0a88dc69fbf02a45684fdd834a2e827edcad7024a2c9a04cc3e9016602627ecc1191faf034c0804ae5825204845724fd5815e3f4e03f80949e3714ac2988f1a9fa3069c13b4fcf971a13bc5c8461783c6185a7e6c0f50da13f2e05780b7157903d637880f4978700b40188ae097770b1c6d44b2b97762c9c59584e916492eee5e18bb309d62eea5e1c4ef09da2f0a571cae509de2b8a7e4c0d508813f1e057807f012a05360a681d09b5314ac2988da896ef2ddc5ba83e915693f1608d81029f87010401e8af69f83183c30c852d0a5e0e942404fbf96522edc2778bc09f7b0e1c5d24fbb8a5614c41024e478b5e0e1c7234fb9974a110c5e24fb79642110c59344a9899610c42544fb58a5614b47448d591755) (ReplayFast.packedGroup 6 0x22a44538e0715160c9c24c90b70fea054430e8437042a3762200cd691bca169c33a903b21e620741478333028242dc2008d4f1516156454244018992424c0e181c50ab2350c08380a1118e15846c241438c46169c34288011ad22024200882f0482050a200c58307a60cb414789748287075c31185a70d0a20046b48de510121ed43c4877f100e20bc11e857d048609140a1828f1cfa05041ac90b71c0e100444a91032126353c545489594ce225487d414392ea050c39e482f9ad2169c33a832d207643cc147881d930215644bf4745a20e0e7c62486b10e8a0f4414d8319069636ec79e86230b4e1a1440487b51002201c1938ea910390c9e6f285a70cea40ec19483270e7a440c533481d842e25123a2d107055e0b541cf862318921ac42738745103a0f4c49a47458b4e1a1440686cd10121ed4398877f048209f46f18f7d06da105409382250e892076624839f0c46169c34288011bca20243da877f0d6219d4879882f0486091449a881d104243ec39e482fa07625142ac89428287050c41751078d6231241cf86230b4e1a144008d692212202433a910711fa0904868903b137a15644df51078c46169c34288011ad244246f2910710121ed43bf8db5177e090c1228935103a208487d5055a0aa187a7e3c1291f8d43ee0a190faa213160c1e98db5135d441e197873d135d441620783eaa207188c33a90fea20309641b68127029943fe21690aa906716042ff832c8803160c2be80410076102c200482f905e20cc87dc40b197e0a0487d50fd8c4619d447e892d052236d4216863d0b0238da871c42d21c543ee1f583ef0706025436ec6bf0db943e626b8d6d098205540eb80231f0607140e180a121da045428c8077084543de07f8209060543ae2688e5098930e7c31185a70d0a20243da8c490d6224242d3827d197e274a624cc49069643ac6f7c4d71bdd43d60198035031943ae0a98ef5073e188c2d386b10d0a20243da90eb122e43c62e08dc8a1db128424c8114a1d70e7c31185a70d621a1440487b51d52188c2d3834b02a61a1440388090cea24d447e90ed085e0a3475b89450ab243cc4a150b58c5e1982624cc4909ae42d462484c9073e169c35886231452436634288011bca3942743c29d1d0d42d662484c9073e169c35886230d0a20046f28d3d09ae169c34288090f6a3aa449a4c49873e169c35886230d0a20243da8c4913a62424754c27d197d32a61c3904298933aa41cf86230d6242d486c82a30c8a169c342880d0d9a3bd46f3834f21d63bbc1a0816f18920da44ba82b1060a32a436b82faa1b309f48758934a16b0e7c31186b10b4e1a1440686cd21b2423c1b490b5135e0c1c4ba50d984fa24d485ac3531bdd3aa635890d913a61ac486c839f0c46169c34288011bca3aa487881411a7a13444f481d706b242d2879c6730c463512878c73d13a54366754839f21b2188c2d38685100237948535025876e4092754c6b121e2274c87990f1073e188c2d38685101a1b34358836921ea3aa41a08960a1eb0c1c4cc50f3a1e21ac413e89169d53054c754829d12c143c61cf86230b4e43be342880921631ed48584ef1870e3bc2876c33911dd43ae1a78deea1d3423c4ba50e7a14a26aa872ce091cf5438e31e8818a1c30c1c15b4555808e01242aa50df828242da86ec709028d429e21790a6a1b70f4c1f750d982823bd286bc14109593d9e2e786a69bc739ec6f18f66882b105405785d90af60fba719ce3303a1435638881d0829b01fc057814ca1a73c0c08050cd81aa03ba7d1c0d502423e8a3cdc02d006211221cfc6bb0d620e7c86645858c7214941eb84d107361e6c2c250ab8a4a42aa866c6b7155537361528dcc9c4f00940138e269de3112477880e90122062a1cfc6b7073d2dfe33c8291177e18f45bf50c79ada420610a8f3c873f43343588a3b073e431c4a582410b5219e486990390a4a16fc1e882410cf24202869ca3b0b52148c2e0840b07a241fc2ec50d18c4e433e3398d449d9f18c476750cd8d6e1ac4865c27d1295432610a8d6ca18f1adc5064eed86b23bb2862c0a1019d0cbe1a6832e8e5707140e180a10e55430e7bb8ef08ec711143ca8762a183055426b84b8a17f14942e187c4a17b1d4c19850bb8866187a85cc5c30fa942de26c90b58226070a859c2a7005142c62e0840b0ba542be0eb84d702aa42ba7b6cf6d205942be0e181c5194a42b6788818ca15718e471b50a981b603f2853c3d7095942962e78d3f86b634fa809c75906d10f961f285d88c6f404c31b439f8d760e7a847c3531df53bce1e883f09bd703146c54de18b6e1f121cfc6b1073d0dde1bb83e2997f17046f5424f849e372c19e4597867e165c2cf86a70c2212fa3e5c3551de51cf6217873c86770d4c19d475b8c8611fa39ec3d309590e7e1cf86b7155632fc551894b214a16943138ee30f7e2aa40fa827d0b4a1f2c3b787330e7a1f9472c8f17047a15f44e2834f1c0d0e7e1cf8cbf211e1d6c555409b832a031404d475b929609f447488e51d5a054c72b8a911bc210bc3ad90a59b3a261a3adc62b0eb5422e330908b071d428e1bb838e9b3b0d4c6ce4cbf8682428a3adc9c5060e0a341b4875b1d6e32fa851c39f068a2aac4a5898704fa16ac84289c5060e0da43ae87b5211317042ea439f86960e7c84450a1826e03f284fc0490742)) (q (ReplayFast.packedGroup 6 0x4546367832ca29f01bc2104d7187a235c2821c409208545362c6869aa29701bc21151498f7213c28a3c5c1081a174a8a2c0811e41450e6f287fca2830fac203851e9e030464780513f82aa0702780c0d31e0144f626d8e70997f16a465f4e9b9d361a1a34cc4c50d3144ee261814aa27318143425137837a09c27e8c1a91fa144d620685d8a26710442d485d8a26316a448a4697881a28da31ac6350d2d44be022912d80860702895c75f1fdd44a62e482709ce70fa40a644b9897212ec3048e72a24f163425d47638a460e1c3b151258982052a891c1510146071288dc12d02293b062968ec0802f005c88d468b8d160cb2890c59504e1447e39c82b4a23b169c342511b80c203f288cc045008606fa760c4331d812986217842d14c13afe40388011c6e379475f454b8a961e6288bc26d045e3a0288ac3cb084138261208ef91c120cb2889c249210f0d148434de187a237826edc16509be372c6ed51118e5e396215cc28f0571443e0fa8ee30f8e0ae279dc3471e7544362d585a9121d442e3d684a6a213027413b51079ad21f02882c635068e1a52881c61d054a0f7c25f5101900e1e4422350b98a4a42e287ecca5031543ee40e807aa1f3181c2958d91059925de516840b152d256e4bb895aa1eb1944219811309be11fa859c0ab1fdd0a9615290b2829705540a550f3815207424bbc40b12ed052e26f814aa1c71aac7484d518e9620cc6a844b7896e05d425f50d39ad240b2867c33f0c261a9a6b3c3591acd20a641484c91a7a433c3d750c998a634d42218d16a18f16ac6e050af82b63bd284dc3591b3537a62e48de8a12f33f46788443188d40f60a9903ca1270f0423e508388fe11f421a83a4a103325c674836719b53e0e29283d7217134fe2708d3e9d87056c6a34ac58c960d74562459789c20d5c0b285969d5b19242718dde9d5310b42b04e7d87860e5a703c1bf0d3a0702212c4cd084a1ff26f3c0d30232434a6ddc60111e536361ae8dba924b18044924d29868a379a67accf50d1e34a26bbc3c5072d35c66b89042989318cc2de8542914f138c3534895881213343068d3c903b00e401b854282b314ac0ac463786ae3bea0acceab053a10d4761863702b207f421b47fd899a3942300c64909c6134e2e7835f0d4d0e7e21787fc80271aec009432b8982135c25c86110c3a075c87a83590392432417d4327826a03f2151c15b1d8d055e29285c307ae1f12076c60f05460d448418161104a055a009c4d301da004c1a5832a8027004c358839f01da0c9c50584d3130a188c3438807100235a430089c3051e39f40a084c11f0629ec6c69103154d18061a6832f065205042608f8314f5134e1cf80130d620c9c26980ec8ac319d41a682910c7a35da269ca0b0c4628e43438809100235a426989c311be238426089490ac20d2c8634561848216cc33a88330fba05047c183d10f8a170c6c68aa689a718c433f88df11c20cbc1a68141065229ec32184d3086612fc0a183858b32187a194c2910c46438a193c0ed0d62004c1cf88df11c2188c33a8ead02b613041a08d471f0625244c28a7b1cf610b44039083070903b600986b114720e7c3588013151e188c27385b30d0a20046f28d3d0e7a050419389850ac2282c0eb832913860d340764561873e004c3588327130a2a3c31185b30d0a20046f2873d0282201c217867512923bd41c2c73913860a3478b8eb703ea0ade5538559154103b631185b30d0a20046f2873d101a1b34403873910121dfc1e9842f0cea270c6b1828d060e3c5c75b8369056e2a9c05a80ed0ab207445508713070e07d47128fd507e10c9e00986b1073e2a3c31185b30d0a20046f2873d0282075c69e832706530d6485b9096864f004c358839f0c462a3c2d986851002379439e81411d8e282c6b489c3177e2522150c6430c620a747318e86853f0e148824143853e0a82009c39f0c46169c62486851002201c40486b100260c9c195834b06b2188c2d38685100e13040aa84d7029619d440488011ad212ec1e7814306510cae26090ae865320cc41743278982055426b81d721ea0c9c1a5909b1ada420487c43278cea169c6b484c102aa135c25d83cf106620bc260815509ae12e430e81d721ea052c0a1831906b23c5484d90c88287090487e401380260f5c35881431451004e624832b02860e7c31185a70d0a20046f286b100260ca484e8a2880273124195834b064e075c1cf86230b4e1a144008d691bca20243588675207620743008141216e004c6a78a8b0ab2170454285230f89004e2649093038607146a19077020e02842b080131b0918061998601051e229a40ec29b06323cf46dd881d1a9e085c849481d842e2a2a195c4e7073e169c62486230d0a050c19588011ad2160c198881d0d620f5c49a432b864e0e7c3118c490d620cac44a48a7895a25d2195c2410afa08f40eb86230b4e1a144008de510121ed44038935085e12b40a0832b06b242dc703892d2206251244ac5a70d0a20046b48833101219d4417c5c10f8920762d38685101a1b34404873104fa44046f14745869a2662200c0e903190c9e624839f0d62188c2d38685100235a40a183270d6231241208916864f36d44cc414387a231241cf86b1220e1d140a1834b03ae188c2d38685100220243da880708020d2c0eb8de50b4e08f42be83290e7a) (ReplayFast.packedGroup 6 0x7d45a1518f855e45b46d4852b15423874505894903ea2ce41a29198a2db3874505916d23320abc2958aa10a62252410281f5068a2ce28b6ce1d1416183c30d916d069e0bea70ec60f0c36181c8c78e1d1f6b45b433882fb05fe0f340d08fb49c3b38748cc82af0a562a842988949040a07d459c868f16814546120828f06ce0d8c8a88e589c3b261470e918f0c36181c8ca82d123360f3433481791f69466e4c28e1d068e183c8c786070ce2466635e9197802629728cac52b0a620aa270ece1d231f463c8c9c3191309463e2958aa1060a463c13c894919470a3c314824103ea396465182b4a32314ac2978394a31f463c182852b1542238446f85910c32166c30d85310a5e0c647f389850c520a3c4a4824103ea2ccc15a87371ad240b4199834b06ca05041378273162a0bbc05181791e0d463e18c852b154236a44c28b2f12913fa60708fe8a2db183c295852d0c0e08bc887c6711c970f342b74e1d8a562a842988949055216c476789850c52392c14780e9221d2c7e5b98b5506ce2c7a691c0130d79347e1e4842698570f2470e4853992e34c42768d38909f325c69a84ef1a61212e1628322909315ac2b6807a908f34bc61583f71a451ace42b86b310a6211c425884f00be0194424842308161ac40248043109b30941fe8d1e90931acc42988471096213c424805f00ca102c21186b11a651ace425884f1092215c359884c9a4f34cc69383f7185d21361af86a49097212424388572092212c4268853108e1044266916d09e14166024804508664162425c4e71092017c02480650c8e41244838853084e10348c6884b099e0e6c68e518d8c9210cc4ed516d87ae012402287b90f56352c3ed842b1096215c3248484a02f1334204914920031eac3648d6b0bea383a428c06500c2128a424c8512002213c264806100ca121c2518849202e13c43dc87ab0ffa137c4265017881a158c429485190a24004264806100ca121c251884909be21341cf88468c8f172c3238554a003136c42b4f8b806e4002027c3bf202e013a4edc04500921212351c9db0d4613241a9918c93b7282c351c35f09921a8c31f916c8d4f3e2c6dc46a38992165c30884330d4627944ed84cf002627e22cbc1650b2e184c30e86a6a31b282c47088df1f41462e1b28ceea2270b74108502b809240aa848c24121211d8e3138762a213139c2678409083e34aa881c20922110b96146862b060e0b9282ac3bd08453b061a99112880302442004ea19b623b046e283e122050e9e1de83a69b9f17dc3424db98c7236e22ccc6310cfe16641f09054870b19fc1c284be90330d1c31a45ff885e3a822fcc1131dd915d629185ad1b9e1ea21f9c5fd0be617e42ff881887db0fcc2ba83eca31316cc86d5187901219cc75f51858b764412154c23504010936154824d067d45f612a8aae9b73170c6dc50bb810a00a278cc67f21753a1e3188037006a0b426afc1531d0d0b3e31882cf01f23c646af46df9c8a1b7a848c52322f9185e01f86168d4f424435343a587820e928c1c5ad21b143de87b8d449b6343d46d883bf0ff543de3028dd69e0b122478242538b06094a230d0f708c135c61c38d70a3031384269517d870e16bc8be4df38d66136c6f9517f885a45fa224c42f070e1122781c0d302323c0a8bfc489088945f62048d70a1870e1c8618ee28a97152c2305141a28211128bdc40d0d1a1d246ad5179819a108a89cd1391a8945060eb9140a2e310bc2668f969de310bc778516d8d4e05548484fd78b4e1a32503c73d1b56375a4ffc4db1ffd094e12983f093ef10241e88e9893df34f47bc8ee293c70efc1d349d981920a224e6c3cb1fad241e4ec89cd22e227dc48386b722f227bc503917b13fe0e1c483917113ee1adc8b689e31ee6134468c517b920e45c44fb915b8d6e456a503d17113ee136c5035179a2e227dc25c8906a2ef13848245171939a45b44f1917113de39b46f287b722ed45c68b884e1140d45de8b989d8a2eb09f465f51738812133c6ad5171939a10248b689e3099e139c4838a070d52412420f8d32940b35cc71b4907920e281a501c40d0b4e13c43a48684920f28148b98a03209245c42da8906a2e7169c8b88f6786be18fc7b35171a2da278c26484e113de10c48b88f969fff0d747ff47ef851a18ac3f751718c4627628b7c5f50d0945b63008a06a2d718fc3534617843a185a8b4c62d0d25459e66c8c410886333a672c36519c903ce37a80f2811f092404751659a8a0e1c8615141890e110c8a04e8f8cee39b42188e8e9d871fe42618ec2a2c71b143868146867709240a9833aa23f355c0fa911f100d458621884d11a95457e7c18800a2bb14dc30287a8a09b0edc1dc904ca2ab1eec278514d834a09c287cc4d11ba543968728bbe9da31d2c3648ed11b69430630d90f89f0719dc7c14de98d0237a2764c6271d913bde26090c09d8319fc7604ee38c4e3bda076c59b01d935163138d449d7f16c477142bb83d20aea3fcc4c3068a056c19e860b229a1fe25e8c5b11dc607d45e84eb78b5e45521bbceb70db102360468376897313140aa84d7097138de1e484209a9f161c34a4573885e3afc34285730aea38dc3d68d4ea29701dc8a54415816a10528acc34722b1456e2628e90a2b3131431a5157885e10b4533481d8b7a20728aac3872085454e404877f2085)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc03c8322909704d44254ab58a5a14c46644ab1a08a377230bc2372131066e7db8ad680d303b4295852d047619bc335819b00d23eb46098e89234a37e41e583230c2e0b1c558861b0c0e06146bf852095630a245de8ba51586467c1f489168c2f181c33585890c2e1a5411d80ed00d2304c2958fad234a37e4337861b1b0607c41a78a5722ba297a30bc23b01da01a460983230a5614b474483cb1f5a46946fc866b0cde0b1430b906b1569185e0348fad234a08ec6098df901da0c8c16282c3055e19ac295852d1d120f2c1d6866f0a6208645a18ab1177a2da45e180b9178a2d34574812504fa185a581d1a716bd2ac60348fad234a08ec6098df90cde19ac1a78a5c887f2ba47e48b12874b3f2458142d38b36186c7f340698cd619bc034860f0c3214b4022804911b212046ff889680d301a429585310a5a03b411d82190cd62ac4337852f072a0d3c440892314ae26844248d75064225aa034c0690ad608ec1438d9480d314ac2b5866b0336164411d85890be210742cd8e411b2a19bc076852d00d2390c19182d31c3e210c46b881f11023b5c31d843f10a901a6297856b0cd6066c2c88619047616242f8841d0b3639046ca852d01da14c410c826f04e2183c30d860700d2312c0d880a31e0d066e335852d01da14c411d82190a56066c45c88bd152626d41d28ab110920c844bc8d7512792ac62c8859b0b120a1c13880c10be10e960cd91a504762a64335893d05123e320cdc66b0cde14b40768531047608640cd85910b3609dc137860f0c32186c30383a5102a3ec47e88199070a11ec70d419b8cd619bc29680ed0a6208ec10c860f0b2218642cd861b0c0e2c7c2b5819b0bda09c40de81b70362313470e419b8cd619bc30786190c36181c7d881a903362ac470e4b1f8cd619bc29680ed0a6208ec10c860f0b2218642cd861b0a56181c74483cb1f623f4458f819b1c3b0e1470dc6df179d2c7e335866f15623ec41e58fc1037640fa558c60f0c3206a40d0847e8a8f19ac11d860f0a5614b43038e891c362c7a17ecebf220e40b2076c5310a5603b42a386070d6a15b4100860f1c3a3b147f282fd1d1619c409983910bda2ac414388489563186c29580331d0e231c40f883103ea2ac44324ec59c3a3b1418c830504f2181c07685890a8e1ad434a86930a5617b43378e9703020d147d889fd1526328c4bc4ec58a8e181c07686b50ada183c40f88230bda15ac3378e1b1f623a5c49e4e1d8a6214ac07685470c0e1ad42b682010b121a4c34a856b072238740c38181175619bc8cf834f124538762c486070d2a06243494ab1967a2ac41f48b3a963f16442c4866b0be12c5655c8b8707d22e3255acbbd15862e9455a834f9f722ba2076c0ed069e0c641a48b058cd62e721a7c60f0c360d3c77a8825160a207c8224b058c1e186c1a788251dea03b42cd852b1dde3b148228da91062231c0fa8b40956b0fa450c431d863a19ac169435196062c141b38b0081db38747da8feb01da06247ab40eda32a186c3038e1d1f6a3c741688feb069203b455a8b15162e0d8c1a88b1e81db207c0764f1d9e3a3faa58ac36722fa2c527dac547235a46547f2861b0c0e44e41a48e8705a205bc07c81831f6944e67f2859b0a560d3c77a8ec5208a239441888c710ca18942d69139110138768ca8e1d235e05a477a51af8c36181c1a4817905a138762a38e1d235b17ac5ce4ab5969e2cd412a8ab4a35708941138b32a343183c30385e90ce145b6404877f1d6d0cde19b83489fcf411419e4fcf82f23c760c38f5685fb183c30d82fd04c23c727dad16d1cbd1efe7e78b1c8d3718e474745498c7215222a3c69b0a5614b42a38e890cd60c641e583c723563ed45d28bbd0f7e28645ce83e91796062456147bfa1ee1efa7dac69b0a8e468411d91a50cd60c648d58fe71d2e261c7da894aa357151c295852d1d120f1c335866f0a56295c5e28ba5173a110c5e5818715d13a5e2c486071d2d0ad614782b4a3530a3c36d51a18a8e19ac8d047bf922e14ac2968a3514661efc4b051a795b2110c5ab51a18a8e183c30c861b0c2a14ac29686071f5a3a24337806d079646847d88bc5177a13a45e78bcb02d6068c0d3817f02f639928d0c5470a5a14ac18c869b15262a544bc87bf12793ed6144827d03ea2cca2a3c60f0c36181c2a38fb4a33f2d0c5b4825515853ebe30786190c36185430381a1033639922a3c52d0a56183c30d85470ade08bc1ac82fa8a8f3f940368faf021a371c0518faf02260f2c8cc852d233e1adc70e91a10fca1f4433485910b36151c59581bb04e5151e536854715294696295852d00e701cc038856ea3431a6c8d0852b0a5a250c7bf8a9ca34314b48d085a5234a2a544a2841104fa17728d2c5a50b7e3dfc2e991a3882224f28d0ca351efe245a8cfc6bd233614b4295869b0026248c52b8a590c4246762df8f90a337004c52f43a58a5a14bc1d251998a5a14ac11c8d5900e60a228c9c27d1245463e52184d1149d45b6307861b04ca098c17d4feb9fd62c72887c52b0a6241b270ec5910b360d647d7819f04e5161621885848d373874505916d130a463c8c9910f0b36186c2c4860723320d0c19e8eb102e21a6a887c60f0a5614b43038235221d464e8c7916d130a3874505861b0c0e0d04166518fa32645b6157916d1b52463c2958aa11292) (ReplayFast.packedGroup 6 0x1f40538b57202134463138e469a1f1ad48b44b598ca2044c23f90830c3a3bb257dd1111d7d2bc6328863105363c62566c3871aa92076319881c958f011c021859f0b2a09da2b2c631051216e42b290fa9233030482a415d82ba0aac6ee46f78dee3fea29ac5af0a69109e2138d1307ee3442213c3fd07f6343a049c09301b6109c48c81891639246606d8b28884f024c0bf817d172900ce01985310a5e2b32049c0db00a607dc1c08afb0162109c5638ad1074e371c5ac8b1715e22d7c22a8b6302f62b6458180d31eaa024c48c4dc795662b1a568c60f0c32371c2404427884e2b1e57d80b301622d740538ad101b62c94131860f0b22166c7e884d300d1109e7268afb0162029c1e4842715662b1c599813b0c1e18640d384850945109e1e48e4d15f602c406d80a5162e109c2f78b2c9c9b2bec72680b101b63a1c5598b169d0f14542868bca9c9b2bec05980db03ae2c926e3c3bd1f812bee56080db155e060455c40db81b62bec5598fca974740543f44afb95f63c445d14b5588a6040a57dc0db15670f2c57d40db816a186430d80db1566010c04180331b8e2d5407f8b6302e606140734b5595e22d8c0c48fed036e2d5271ec0d51b3d38861d88df49c3b2d2c55a8fc286f303541bc4e1b8ba20a222b7c52b0a5a15ba6ffc23b1bf115be8d0856e9b1316442cd852d0a6208b410c8d8905d6033471e4d9586ce2de2559c0b5015e2aca57cc12902362be25a5c041007e2d2a6c1c12716f135fe7198fee974702dc7ef4ba1855e32925c3c23b1b291bb639486ec95f714ac29685ed1ab12ad61778ab483ef46440fb475f8ebe1fa257bcafb170e113c2298af6970f2ea422c8af896eb0114070833c96af3c8c04a4b3b82061c14597c7a709292c8605790069617183c30c804500921202570c0d702052b360218ebc83ef07dc5d14035808600d21d3c52d0a5e0e9a0fbc1f715c2061c5c3433d8a6214bc01990ba83ef2cbc5ba812301d2186c3038d7f161603540fb82af05a203bc88786ef16ae1b9c19e90b315990cf659780e90c36181c0fb82d1221e2d5c5ba836706c23f7459041f7965e2dd419e8b2103ee0cf45908b2f16ea2e8459d8acc97430d8c1328ba096770cf45908d7f161603545978b750246360c0778abb8dde1b9c29bc0a91fdd0cf629b8fbb167635fc58580d5165e2dd40918d8301de1bd43718b57067a2aec12a8dbf80fe02c404a4d83965e2dd429585310562081459d4d7f9afe2e1a139c0d504e535fe0ba8ba29aeb0b547ec4bc389fe128a5d2c44b0fd12e0e3748b73814e4042599c52d0a5e09d2597c66b17492b2e3498ab183021a5229bcaf517490cf60be8b8684e7048407741f786ce2d5a076c22105ba083206dc0a9016a2b1a034c0db067a03b4034834d12b20c1c29b40ed81b60d2c2cd861b1b7d01a606d834b01da16442cd852d00d235f4887826e80d301a430d860705a23a1c06d834b01da16442cd8acb008e07dc5588272959701a430d860705a23a1c06d834b0b22166c13b8043156303e47f04537921214ac50080690a6208146ba8958867b03b4558833d0a6e17ac35e8013134114de076853695630cf40348af516fa162430386930d2a036c1b1818116590cf606d834b01da2b2a06dc0ed01b60cf429bc6070a5626f4034860f0ce23d2c5d28999070e268219ec0ed0a56036c4de8ab1138a0cf43d488090ce614dc0f880690c36181c47e8af51d7e254c7e782d095630cf407680db0a5626f429888fd05522bd45978ab116652cbe06d80ed11fa09f435a89c295eb17ac8cc433d81da036c29589bd00d2186c298860711fa0aa4166833c956307d41a38952867b2cbc4a941f78a5a14c4115821881ef2ac402380f681b707dc06d80690c360d0419e8307106a2e0a19ec0db00d20d4c5b940f78b22166c1a98e211561036e0fb80db067a01a430d852b06922bd474380f695eb232c47488571046260631090e481ef443c4c040db867a01a407685910c32166c30d85310a5e390406d8af515962f0c13880a10362069405181b7037a2eac01480e71afe004c35e86690bd2212459580f712f135fe07c896a978703b41694b8395ea2ac630d8ab095eb3a1c418498180d2186c30382d1030605bc07c8fe281b703b456583531301022e8c387a8806b00d4298852f0116036c0144acb8b22166c169826e93030abc19e834903ed0e46120868a867b07dc1a381f7067a01a45be80690d1e2dea19ec1f70a5a0e4419e830713010cf62c486070d260c1c1a2833c872307dc34780690c1e14ac183897f1d160e444b08fbd12d50b4e2968531211907de6bf8b8303ee0b4c6c186070b121a5403485910b36186c19e82cd2182443c8a68fea867b25644778bbf0d6a1d3c4c287b51efd0b4e0348b7117860cf41838aca83ef01a45b88bc303ee2bd472682d295eb01a419e8b7117862b2e41882d2867b186c2cd833d16e22f0c743904483ef360c6ff8af500d214ac0d681a1036e2c247f58b1d1596020413080a91692027c375871f1c3625fc4c389591e36188459c90e503ed386e30d852b0a62181c83682cc9bff01a45b880ed0a5a14c416e908d1691360e034830716e12f0e0228047178535fe296806901da186c29585310c0e2dc45c1830713020b346be8b4905ba2bd40d0906d1fd535d60fa8b3497872bd416e8b48963f)) (q (ReplayFast.packedGroup 6 0x8ec1684e4f860a0b42719c1f105a137062db8dc09c1f16cc7b78e6c90870a3c4214ca3950235ac5164b5584aa3f5259dc11f0766115424a43e58b521ed41f287c491ab047c59d48d1816640223ebc52507361f5a372d00b07d21b92466c0d7029122fe295862f0c3d22b614d82cc913b04dc806487581ae2d5242fc0a71c662dca41fc3bd209d20b685e90a690374374374481787a63e64707480f879610a23cdc54f1af90ad631481f522a2328c15a836521a61cda106c5370dda083215cc62505711e2e34385f7101d135626a8e708ef3131443541db8c7e411a0ecc1d903b601ea339c6b113fd18d6358913c87db037485042b9805e00b415c42b391aa0fb4416877905650fb676b88d107da2274261879b0d5218d2159ced711a20fb444e84c30f361e2c45f88171d62241c0178031005a0a3c159873b0ce6355440d479b902e0fb444e8ed711a23ac448384c3005e00c40168347105a206c147824111aa1de4159873b0ce61cc46aa88b5117e438c46647799dae2344183883f07e31aa43f643ed90be0fb4416802b00620f4c3bc83f10efa1e44456879b0c5621d23cdc79b10e922b621788748ef316dc40d43ed9dae23440158031068e217c72788bf0f161314456877907da104443d88cc8ef33b5c46883471c9e22fc43a878b098a1de44564e4f90be00ac0178e4e9db33ddc6aa4e4f9c9e21d26d5cdab22c13b5e42f85b31dae1dfc404868d10e93b5e01580311de536fe06b814695ff02c410f8aff1b7d362631c839b0b8613441eb84310f0e0ffa01bc0371b11053e01b814e985700dc6154ecd806e3fa207bc03701ed3b2601b90449d8b00dc7d74547806e151a424c0371091166601b85989d8700dc8344ebd806e40aa750c0371d413ac601b8ec29ccb00dc7d0424f806e093a152c0370549376e01b8dda82b300dc0ac42a1806e0a8221cc0370871398e01b909e813700dc04d472b806e1caa0a1c037028535b601b8d6c9c8700dc72148c1806e230270cc0371c31057e01b815e896b00dc25a4dcb806e372a258c037096110de01b84369cbf00dc7314e23806e39926c2c0371cbd2fde01b8bf69a8f00dc7114cc7806e351a3ffc0370ffd331601b8d84805300dc014407b806e01ea432c8651485301e6638c0719893aae5f48255194d383601b83c91c193aa62658f9a8ae719d42b948298c4e20a22c2c5c30b0910562d484148113010404448db8772236a2bac6750ae932a62d78ca88dbf139c36f4ea78c4e460a129c57704a50b3e01182ce9d27189488f4e8b8c464362743c62322e139de2d890788cb73d2c32d4c15881630522b7c3cb0add36c631282b482c3137c6d8408f82c2023a224c627089139d62d791649c9f16bc861400b8232002a2cbc3570b2d39363188eb09c9318c47554e478c623daa166c631059938fe26e918c85e318c4178432b82aa0caa45ac5ab1ef903be01b83cd0472388a005c0d301dd000e1f4905b0dc2025c001800b116938862a985e38aa2399a044c0b71c41021e0638deb01120a2404385e29c7b0fa460b48db89d2236a71ccc8d06c633822ffc5830b0219dc21785ff2215193632685549b8f158c4704db380be00546c54daf8b7a3cea634c455184d319e63383f718d135fe69e8f791a8935e67368dad0fed343e2b18d9085a318c41684ce5810202a437786f10e0e1c4c0a484cd03a1273601b89cc998711648034cab815238f264fc0a91afd323e1da8031016e049c368465b826e0f14251865b204e0b2421a838e86370c6c78a44818ca2044c2404c19806e410411d8ea6982f02bc8044bd5805a00ac5ea4c1587a217041ff4bd194ae2bee147862904822bec5e8836105f92e9e5a28c8f06c232225a2c36719c92bae08f810291cb00dc11c807a91bf00dc6bc48db824a114c24a8e3f0fd1235e01b8045174d231e16d8fd89187188c6d7909c916b00c41f483b51d2522c60ba8cda895b10c425648a38c523b3244fceb70ef31de43fe4427884e305c60c83f5182922661eb8db70ff9224631686b71ce9221e72781d091030d1443dc5bb0c5a1ad434a4877851a210a438c3870c0921be35a918490d716ec68746059aae18146aa48658c42374a42ac03d1ced210e2918e38906310c47b8481f8b4e1a22033c3e9206500de01b8066903b188c75440378c7e18041af904709a6136c8c087a10d52132440e8037113222c445a80398c46169c86c4037806e00e440f889f11b6188c8c191711186168c76c481f881a207c45188910ffa1224306481f8c46169c86c8db3110d2076435887110de21dc43d806d8862169c7b8406b8b4e36ca033c855103a231c42188311102207c0fa8865103e019c01b806b0d6a0a2446f806d117309f464f4865903a231c41881f511ad01b646f881d118e019c01b803900da1314432842911720e1c2088caa91af2074463803700722bac43247f984921fe242ac881108620c4472881f10aa231c0fa85b5110218ac34288090ce63b2443248559062207c315856311be15648ce88d690872d1442188811b8e330c42a88e499871ad446f881d118e019c01c806b068e219440f8289070e09f46614dc780ce01ac0368dc711ca207c8ac9105117216ec43288df051210a413e841119ad371e5a2884311022156311881f21ca392442a4db3899e45ea689c39b1b650e462da839096af) (ReplayFast.packedGroup 6 0x2f740de8fa517cb09f45f24bdd974e30f47928c5c97b32f740588e2f18e233ac27681d10e221c4c37d8e2517b230fc6204bd98fd231544688bd89e4b2f8c7928c749c5f2fbc6358c9319ae3de463d4c7198722f7c6388e2f18b13e4e2668f92987704840938c3a9ef3035c7e286fd1c4a09f47ea4f2596421fa4208901e9c5f1fa471790089e37035c7e240038166000a762c1a51d893a8626f8ea08b0b19dc2c241578cee055a4a0cf79128121d609488749de3169c8a34ecd843a3c92167c341059d041608c810483f308740fc4c6180863b322cbc4e10b2d2f362d78ef082b30d040ac472b86b21caa2b2c2390ac911be2058a2e857f19bc15f446988d211bc0e042bf857e05f480642bf9e3605e43348bcb202219a480e8c9701623c6c32183cd057e31845e6901910a607443898e2517e631f47e19008979b190c2318bcd0cc63f3215fcca508ca18c415f8bcd0c3d3f367ad82bf07d9229e34486232201192632488a69e373f343349011031a069478d4fcd8cd230b466d8fcd17e5407e7178c16a0333a948078484a02b06fc23581c4a02305a4806c66921013e967e08cd697cb3e941b38b5717c93f965d38fe499ab33546664d1f8182347a7facba7190d233604088cc9fdb0fd46684f1b99d2336c693c3611a153186093811b18c1346e1e48f1a9843308468d4beb879a128a426cbeb109a349a7c4c17303813c6e0608422993708941108c9a9c57169c6e1911c9c47324c78d8c989b67141420f4cdf8e22337c1a44c2187fa3082676c13d0945339605480af17a5338e31f8c898b9e1a82641cc8918b20b746414cdf864a38aa2b9c6230ae533561b18cc097af2f5c6594c8199022f7a65ec6070c3618647114cb980c6239265ac5cf20f53276316834707d931ce0628db311c9311631f8669208d2f5e01f8bd717c6333c6608c7504423f3a61fcc3906ce3112042c0851b1530266398c3f1812339466a4c8b8966131a49bc937069107b66be81ed05a1319606c911a98bf05542634c5b82660e22619c239192130c66188c8a945710342058a2a97bb30cc5ee4c43847236622bac2410ae930c66188cde84a309445ab4c3d988630f262bcc3f197a0ac464e4c358b4e16ac8984bdb8b4e3e247a04bd7805a00c40158bd681632f6c0584c3186c633b25eecc571862047461a4bdb816a2f6a058cbdb017202c45ee42d985b2338c63282dd19710b6665a8c5f05b2316a65ac2db05be32d2713c52f1c4d3fa605b803d023640bc80f4c4386ce0d946214c33824230ca7e6c27d16ad3d567aa82050a62187a783c71d03f534de7838d368b3b167413b4f57805a3f32673cce706c6341a647c0b7191d315e09181210232315a672c0d519ca09ca648c0431ead321663a8be31c7a333a008c0111b1532066448c91190231c464981231f9d2f8616e831297b72f6c05780b717c12f6e5ed80b3190930f661d8363187930ce093811b18653f9e02180bb00f5323e0548c248bbb08c411b82d08bb70f0c64745718bba15c42ed4fe59982321c1b18ccc9fc7302c6438c41195631d2647c0c7191d3f86205840d121d15562e685549cd3092c73482709cd701241dd807a820b034c0824c8f802239aa1c4c0e102290de63788c8e800f048479983790dea001c3b583889fbf04cc2514ba58df62e942514fdd93ea0d344d74fcf876a40627e5c3bf0945025e05986d50dc2102404b42c18c620b0430f4c81808200fc6404fc782663af2372cd4320ee3a74006c0270cc100262208443001200343724fc39a622fcc1f48d169f83302c1fb8cd097d7349c1fd83f5183d2b2e7488d768d271aa4316863f0d261a842c38aca95632f4c1fb8bea8d271aa4316863f15621a4c2c381a90d3d3aae11282271941000e1da80029bf73aac6654ab18d5218b40d48e6f0b0e2ac2367c241177e1b3c45a4d4f9a9e1a821ffc40d0b820f5c1ff8dfb22393ef61e184289cff10c473f91609ba312646e84dcf848216d46e7832c9f0f16a47c3464f8c6214b43278f689f7304e406589cc9f6f0d8472c457587ae17042ba4c2b808630aa7dac0d7077223527d7c0c71f430f0c2104e31825238c215dc541057609a430f4f9b89de3f1a7ccc0cd0bda3fd27c6c5411b213dfe0698fc49efb11540698f2c9e1f04ec2514ee38a56150c85a802303d23c3a397c1f51cb21cbc771401d803e00720f6c1ed04313de6147829112a53dde14789849ed713bc6274f57817e01ea156c045008e0be200ec01d05593b5e023822f00f51fc676b908b071e1fc273eccf11cfa33ea7aac1e904093b6675b83871db13556313862b12fd34de69b8d328f8f228c3e38d549dcf3d2c77389f89e97102c20689c89e3b25ac4918bd113bd3c6e1fd8c009e2b30945b98bee9e0f13b42758d2c9de706ac0c547f183d2150a2d8c5b10fe138de2828e368dbf391436f4ed7804a009c1564943899a24f236fc6df150525064c7828d12b124fe10b8f3c926f3cf46c88ed69253132428f491f9286076c48f8ef3126d247e0ed86a90d5e250449f8601125201ac48f42e5885e0b92779c013123d1d26147832c8b330f7c2cc44f589ea1d243444eed8c7e4602037c06f06453b5e14d831905a1385e4a491a3122d27be2d484110bb91e0621783d3070e3b8c4f78e170f9213a43c083ea9c2f0e1c70b8ee29d6701dc7594eb1846a))) (q (q (ReplayFast.packedGroup 6 0x33ba0afc6190c1e057a69bc6df1a01057e30d815f0709335667280a7180112d625a84bc99330dd45f345ef8bde3ef264acc99192900360068ee2993334dc64c4c959a6e325265cc3c32145020e0418215005132763228bd4878f0f1c76b4c99993213a4649401f9bd6007c8314c81a316332a639c0d5206e09ca62bc44f0766125249cc90f081624e262ac6710c5e3dca61fcd3518de1154692482d81ae3ff2329c65d0ca6187a237c46f10592f5e10b82f897ab18c47b44085818e02124b3c6230c4218944b345ad8b6a16b2565c3191d9e364472e48438cf2210a407c155097901ce039880e91d711bc54c48e58e961b246e748ab864230fa03bc077229d225664b8d3509d634e2439c489184d216e2c685950be120b62048a388bc30ac412a88ea8b8f172488b44258792413a142c6512135097643988ab070e216a00ec01d0c0201a200ec25d2276007212ec01d09be416432185b11129007600e8345050a007412e85c714aa0a1400e85c7210a097454d89b5127a188c77c88070e72158c549834112f207d478b401d850a20b432185e108c618b433d842510d6062464e849d093630cc30f818102ea0072416c5e109c6097452a85e109c60a142ae825d1059178614285e110d605d421281811595178612e828520922954212828504ba41245ea85e1105a127424d82390c9a23925eac425050a2f5c12e8285209222f4212849d093630cc5ea8c099a6234e41fd8c2c97af06040ba8acba25e127424d8904905b27f45418a9b152a24f412085b522be3be2142c0b104ba180454c425d850a0d1412e428584ba0a140ad84330d02137c64046b386c6342a142c28504ba1acc2e3c5c71d591ace142848718ae297c62a8a4e8d231aa45e345b186a63022142c42504ba0d4c24e849b02a61a44619901484bb1804416825d0b621094416825d0d6616ec13c849d09360a14143807b1046090403d88230032006c3168347106a422c434872f1c3d1ace24e849b0d66241212ecacb04b9241614288e5850e01ea12ec82d18e61094416849d09360a14143807b115223a412e8822905b02c452e8905084a44ec0588a0b0936238424e88e5019225241208c33151e2f5c80a81410ffa20b43d9834d1c16270c199895b1eed2f5e0588a8f1292282c1ac89c3177e1d443d887fc920b2b2c4824895886622541a449058162241244ac59917ad1096300842489eb16cc20484f4884b109434088950866137c0b28c81a0b2372c7ad4c718c4a259244ac425112a29545278c71068a297a638c48718ab133449185b51ee228642fa8da0968b21c45424895884a0d1462a442598e244ec5a28c71084a16c61a385631e3910965a28c710aba10944fe8a83152a0f5c33c834712f224f42b18a2f04822a4c2db90b90b6110965a28c71090e15741a385631902335465c8895084a245c15a8a3299ab19e4545893514522a142e190909973258444f897e990327d44e9889f140131c65a28c71159631ce5278a5f13be248c12085b50fb220240ab855d14b131c65658c55968a121c62a8b45090e315e638856318ad31c63fe88950f623b7451d4c5795222a14514916d1db5315654d8a830c4610bc51785b30d0a201c3c88445070e158c5494c3f863e01ea61dcedf0ff9302626f90591bb5256e089895a968b02c45a28325068a1af448286a302b6190c0a584df030241646e58ceb0cce3c625a2c0b1168a44ec058848714ba2a3c51c889515312d164828acb8866190c0aa84df18123712482caab14ba2414547495b86b23d82482c90512af10bc7ca8eda920b133454c475f938e24144f6887112ad16b62d6891e88d343dc48f425d899a16d474540b181620974295852d0ba2126c6ac425d8cd20972133d0331e462dca12ec5d10162126c69d8c330ba202c4234849b0c8634ec639867b193a099c225860104ba11ac237875e84bb174405884690936190c31686911a7631cc33d8c9d068e0d14133844b04ba05d45a28e9110a62b2c3af895b1f86388c5158f4b056a243a348cd3b019232e44ec401da2760d1c1a2867b202a06341ac86910039097689d8347068a19ec0e28d5d031a359c23286910c3e0076713825d003a0f8a5f2cce719252d16236884c88d3099c05885d108d2010c05f82650c021af45a28d3108df10342374b45816206040ba84c709be2f92234c2670162174430086bd08d234c461685d10d7a2d145f98c3984721f0a5a2cb730dd238945a2903288d306040ba84c7202a11a421984df17ae0d4c604c9db0b320d225f2c1c30266126c47243378c1618c419b4bd7886612da133c5d101620f247a4425d84ba099c2d04bd5893a237a15fc5a71b86207a058c2bf030202c25a2c41108dd1d7e6278f150ebe31aa2b4c3b1174502c615f8189057e05d4058866f0cd22d142b481b71fe915a615f80b1030e2d145ea846d008a19bc334849d079a17446d980cf1dae01ec10d85691ee6320461c4b45816219bc3348bd7036e2d145eb866f0cd202c40db8cd497af02c415f818708d601143378669093a0f342e88db3019e3b5c03d8569046a3dcc5f28c3b17ae30ec6044c3d86e20ebc1ce4c0998ae3022058c2bf02ea02c25eec6e716e52f6627681d081630afc0c481870cde19a42e8844b083e38bc5ec8467081602c25ecc44b031238bc0c3840b17b102c60588e2f18e2) (ReplayFast.packedGroup 6 0x5bc5ca800902e200d6004803501f23efc0c882c5194a2be4137c1f716522edc5888e73158103e63358011006a3ec4137861b0b12181c34a80091776183c0fb86190a5614b429884c704ba2c741c2831901f233246c281b9075509be0c38008806b19ac01a40db967e13bc59e4035801206145e540098cd62f2c33582d3001219ac5e5400981b600d4004887b0022107a01ac01101b6002434784c304de40fc01a426f8022036c296852b0012183c347807315660f2c1a381890986164430a904f1d0209bc02f806f0d420bb465e426f8c322ccc74084e5090201ba06dcb0500122acc00480110312183c30c861b0c0e131c1c285910b3614b429880db06920c64664826e81b7036c18ec06500be108201ac591006909c61d281f6832b2b5c0fb40db8b22166c30d833f01b62ad40498079209e09c206dc60f0c2a06f465e40359cde1b7c5e7400980222c3c0048fbf006a3c940fb852b04ba0cf40688441178100d66108009806a00440048fb1165612cc79187be801300d406d81730011036e0ba80348127166c30d83410f9a0cfa042cabd155d00d6335803480d3036c59280b9162d00d67d88b311f622da2008c61b00d2004401a856f00ea08d404290a902de0b32042c03500d215bc03186070c1e19c428586b70022186c7588ec9010a2dd41a48194810b00d4034856f0c0e183c338850b045e086c273809315a22bbc1d3843f064100d60348ab3010a00442cd80350b2214b4298813521520c646648270810b00442c8859b010a06b455a8c6104ed021604280690022140c18e432195ca2eb218ecad1074e2bdc019814e810b166c0348ab3010a0c740ca83cb0a5614b4744841d1d2e00442c8833506420d2219ac33510490216034808500210c8672088aa863b0044034850b05a705d45ce403383ee14ac42c886d070e2232008c06905a601a401981350a5614b41e5823b1d12107472188d7002244b427c819105d70b1400b4011847604d4008403380d200cc169c3cb234215bc073c071084500ce03485910b3614ac296803306420c7c1e58ab31d1239047214011818e0f2c008403395ca07dc03484e7006214ac2c4852d0a6236a4019818d09f2131428583cb156608ec744841d1666235c70e809315ee370c021831d19922b648128bc4806701a40638da90c32139c30d83cb156608ec46b80e7166600cc70e843f05a613e40e042d3837e2d7c56c82eb05a510fe5d481f680d301a4303860f087e19c435d8fad029d01a621f80690c3614ac2988abf05520b3255fcb0100d2139c58e843f1602181c30786710d764694609903101f910fe21f8abf02e22eca55fc66b00d2360c21f8bbb09ce14b4298851f163a0c646648b8d07572be45778b4d01262c3c0fb80310a5a14bc6fa8abf0f46112c1d59021164e2bb459d8b22963b329457c81f707022c7458a8ab9029a2c226c1c43f030a2ece3358520971b13646324b5f81262be45d64b4d968608745a64b4f963a04a45c8443f80d2139c21f8009961e07dc5c88b8d1572002456f444188822b9a580c06909ce2cc256bcb2715ae3f24580443f8cd614840b984e70cd607dc21f8bc4966307dc5c88adf1f922c2256cc1f716620e965af83a515b12cd65a791ab04462cd255fcb0f03ee00c455f4af995f23c625d6c1f7006240845944b199632360c5934acf808200ec5674abfa04a2afc5934b0f83ee0ed41db8bb284df39241374069975a1ac4034482586823b24031806106450cd6307861b1d920cd44124ae595ca3f6a55fc1f700621b448128e2517662c3c71e8abe9e4b07dc5e08bb715ce00245604bad8a42061c29084e716d30624561c1f7178a0edc0fb8bc5177a2ba40048ac2833707dc1c0819a869f07dc1c08bc5069e2ef45b48ae9024a02e45988f5695fb0f041d681f707022f141a78bad15d23df457e4f238d1e131a58cc12b02522c625a7d1ab169d3c66593811f15d92bbe01f803d15dd2cc6111821f16613b8e2dd8f809d0316442c491150be139262c8859b226d38562e48e809b3719445ea84711b3537be23b84711c9119862dc86609b9b0ef40b14ba9875e0edc5d44d3787d2178260cc64308fa11fc02490931831343684c807922f134261a982491c292ebe6868d0909d2341a2c7c58f175d216e88a885a984307dc5738b111f922f0260ecc2107ea0fec60e4d1381a6215224ec49d093601ea475c4ef1f6911be23788ea87ff13341ff406f80e201ba512c40914491ef62728d3682cb45cc3de87f681ef059407b47d18c72344a230c61d08560e6c31c87970fa2118267accf51a5937261208679217107963d881e48d2f102434b4bed97de1a3c5f64db98ac62a1243bc3531bdd1f4e31e88768f1b1e346e4400d8c5e0032202c5c307361e243e98405220636e2485c7d91dd6242a2cac013143114e65bf899883fb16542cf835903fa14e41ac8dcd158d07f61ac81fd158d1ae635c91969dbb3e1c3d74d718a4635c2756c631115619c2732c1311eb1397614790aa857f102c15f41fd83fa3732719ce1f0f5d11862308db89c5f184c3384db787ae36dc8b040f781ee05741a98de9049a2b1e1f083df158e00a2713c16503923992711ccfd18c6114c6804e1f8b5242c2638c62318e137ae1458e329bb70d946494dcf8f62202c40f4dcb9c16203440f4dc3838a1f340e04d599c72)) (q (ReplayFast.packedGroup 6 0x2efc4a54423881617042d487b52196175a037c271098213145488271098a2aac7778271098a054c52f8a3b23363774763894b04fa1704205826f0a6201bc58f8de5084624a469e45318b52120a138c4c104e214c4547430389b21fd430e865102260d6489183028a6309c4298454793ea293c4d7834d0522382449a4531898228a45278dd710121ed48ba893484e309c42988a5d14720f4c2d991971d5e230c26481410a3e165453d81130a8d165631190f88a6309c42f78a190b2a207c4008de5057e147c2989161144114c61ac81130a6117be13884c10bde0d645038141216e375c4008de510121ed48b09175125917be1e98359103e20046f285ef14861fd485b842b21ad17be225918f1b250c0e21b821506050afe2648e5084e309c48cb80130b2a248c13e85c1057d09c613885ef141629744e18623069a0a441c889488bdf09c40a98ddd1d8e09bc75c83d700de2c7c211851f1ba2132475a8f6f094d0a5614a916284e309c42d385ef085e188c2f889d313320d342b082911da21a2c51087e30afa374420385d28be3188c757911d0992202428f87b5080e17c447e857184fa15c22f8c407223a20046b488090f6a169c2f88db50afa174a2f8d175121117be2d389df1342179e34488011ad22efc491427182a60d4c6ee8ec704de08ec0378b1f11ae070c26485a71d1628644b585c104e1178678e892312d615641208d5722be29622efc7ed09f642922d0c4d11d15166e3ec891a8b2343dc542458996422f8a2b7c67b0b7a00322a5c5a90b6e25222a3c1c1123211f2298c47d1232071a09fc2ff027e3b5a001c0031bdd14be0018d9a8a5b000c2ef452b80063992160c003058114560018c9c8a07000c32944b580062f52259c0031eb111060018e688577000c15d43ed80060fb2043c003010d0ba600182e8887f000c5784429800637a2212c0031b2d097e001825e8593000c16443ab80063eaa1d3c0031c8d0e960018f5c870b000c7ad40dd800603721bcc0030b410dc6001861e86a3190c756434f86ca38aa19ec5b50b66245a19ac37107390c862ee8d988043008401383df0ffd0b4e2058a2885870f446e4428580060a742f38e4c83db08bc0f6427188162f6a137c60b1c5d020e021808284bb12d46f642358d5a1ae2102c09119a907de06685ee8337044c1424069823a01a20cac49b2125025e01d809682fb189c5e6415f8c161fc20acc63102b1053e094888681f300b47e740db8c4e1e02049c6390a9502161e08e2080e7134473f406984422f8201ac3b31ef900ce06683c91c31001e2218caa8007001c0018b94800f00d401940038b36000c01980070a12011c032860f0b2218647878fd113b500ce0038049008a000c585803315ee166c02385911fa1001e04280690cd2001c5ce4069800601a428680070b22181c0b5817b02fe3b14039903f22d6057c36f8b9880d301a4042c007172901a60038003010a03bc001817f02f6186c295853100d2363c1028092810b001c5ca80850c0e183c3388af5000e186c042800302f6363c0bf8fbb0127186c6c781f707022d4c56f8b3915722c542f08b70810b001c5ca866b0006001c2c486070d2a02140b5817b02fe01cc0af84c6810b000c273817b02fe2b0a039c60f0c2a036a003c007006b007400183cd03ae3c3a003c003000e032c307860707963ee433891a10a2a10a2003c00302f2001c303860f012619c400185eb187208e40648085006a185403986bd09a6053c06dc1a7034632f2049c0070006032409c884904722762039c1d70005001e001817900e6001c30d919505a102160c0800280e7001c0018fbb030205e403981f716c62dec5a08bb7158234dc573407382fa000a003cb0f000614b429885470cd60f0470e8007055e0b1476982c319920d3a003c23b0cd6000c2a3858902d205e40c091690692024c57e4003800619a400340698cda2e72003cb9d000619a4003403590d60a22003cbcb030e001a00ec4990039001e00180070a0a00740c481750792141404280118a0a1092003c0030cd200440ba80068023164429585890a5a443c11a85f11c95001e00880030cd200d4296852f00d200744f1800700e502163078615094621440998cbc80e707dc5968bbd16862ba45898b7d044a0de47fd4069806a000c33483cd094213dc6198bbd179e0fec56940358022000c3348baa802319bc00140099ae60a22001c009006a01cc0018009002205d40348fbe80e7000c00881f70a5609740a740038022002400180698a5a14ac034400380062e5403980031f7e002458c826e80e7000c7df8183184101a68d08072800f2b3c1318b4a8007001c00180091fd5000e0c38003001200d67f580078012181c3078af50ce1000e00486070c1e19c434780030ade468400486070c1e19c430d8eb100220d243e586bc8007181c30780090ce206248ca8af500122c640fb8069166a001c0428035164a066c001403583ee0e0401a8ae3161a036c5bb83e91ff62d7437a86e316a9001e004819504e201a458781f707020d441b38adb16f22ddc2218006806f17ac35e4035966a2c3c0fb838115c62c3400384431b2a2c0a004c009006a05bc5ca800902e200d63358bcb001200d40c28bbb030e04d41e58ab3006e07dc0188b9116122d3c55c8b3916a62d241db8255007e2bfa01ac009006a) (ReplayFast.packedGroup 6 0x115e66d807f083305c463a409983ae321c05b8cdb0236139c5b58b671882034c22b8be303a2367c38887130e2e1b9c37d8e250de21dd47e28fd9001610b416a863d051a1fbc31586db0fc61e3c5b98c0b008603ec2438445076a0fa404c84190b56422222bcc4101a6075c64380b719b6139c5b58b6710a2336427b8cdd10b23e8c8038cc31ff2367c22b845b19a20a3431583bf0db61e3c2228fe904360c24660813d1fce209242cc85919b521460eb8c8719b6139c428885982e631d2428c4871882034c05b90071b3e112c22a87f522cd20961fd8c0a900b403c6674803830632023ffd00f19a11fd674e8cd08fe32e9438847cb816e02a466b8c2b18151efe1f48f13199d1e061358cb286030ee41d883b519b2334466784671d3903ce0698301056203ca3afc23b19891d166338bfa8d733dac62846ad97ea2f7c2758bf08d2b16ec35591048d1f1a3c2b1817d0cae1a542208a331b561ea234ac17d0c46195c35d85b31d5e375c40488070efe1a5487c8a728d2b1e4426483d3085e0e1c8a084488d1f05f451489750ac62a1443889348d17098472d466392ce1a1232bc4d90cae15ac2b6855d09321aec0ec851f100a390a32bc49909b217ba213c427104e110c613465380ae074230fc0d705be040204bc07d007602bc01580972041186e67d8d0109da323230ccc0505ba2ff230ac0fb0a35183e31f86078d5e411a12bc5b51cf641cc12b45ef808a39522f6d00f2032126c23e45e194aa17b42f089d704920d542e785970c02291451f908702a6294c8678c710992374c50945ed8bc2423c4eb45e18bc2267448e8bbf0e9e1ed42f78a5104fa419c84445e18bda259414d85ef14a20c6452a835d1b1a0d443548a531dda29142f0881e8bdf295435785ee8be33ba4769856b1ebd17be0ed8a548bdb29541bb906714a63cfc77685e11489179e0c382d08bc3200452a8de50c02458451f459589b2137c27184c9150616542f08a548bcb16ac13e87b50ba9178654c85c1145e11bc76e8d3c8b2b295451785631afe2a4a2c7ce511d161ecc2bb8e0b1b69151e13e89170b9e0d7c83d827d121e245c30084410a8e245461a88311dda24322a3c27d06ee245a181c49903ae0c0a298c4330b323712296c6b722b1127e1a2889088830f8c31a8a20884706bc7b043e39442286c1bb8a1f07c6188c50743e386be1a1c3d08809143a0e463da8ef086ef1aa40ed419189823c440c8435185363b4c4018bea869f380c25342d3881a3e4a0f6c40d144904fe2e087d4819f033c037850709ee141409f84c1093227fc1ac81ed05a60d3c50c918f081634ca1a7c3590c46447440488010f6a37948b08a21081632fc19bcddb1a0d0b4e1698a4f1a0e324c2e08623069d07b65478a5d14f6165451c413f819e01bc27b813f066e0574876413f8c6a1304067806f027e169c0f683510bce277a1a8c4990a8e188c1a889d321f227a21a8c34d0522188c1c8881d125907b624c89a11332269c2ca89ae827f12644e18a0b14ba207453d40cf8aba04fc24f80cf09422412067c13f03da141435d858f0f9e1aec09f8505094207b4424866f0ac61a0c06783511cb5033e32286831cb6061c1a4818905360b440678d91036e0bfa1a8c187126d0cf675288be866f054c1a981c2857f0e6c03941ed827e128424f8905027e13dc25084990a0a1aec2c586630cae212425990c501423e2209fc6bb01f61fb435d80fb03da147c20e841b17ee212435d81ed0a3e17b4137841b083a191472d8187020e04fa0f6c4c909823b4c2b1896703da293c50c8dd309b2290a0f6ced30ac6259c0f685ad0d0a20046f282be83db3b4c2b189670982131472b84d91dde108c3af8685100e455c53389751cba2a2a07dc06f01f605f631f8df281f7131426080fb152201bc19b8a3b14be1aec2ae817d1a7a45842648a7d03da147a0beca5f138a28ec3d787ad0efe1e4419e8a0d02a60d040be856315450cf63d98e0b0a610cde26280fb14be261c31584c1152210bc51d8e5700de1aec19b877d0f5a34f4264851f0ac6101c6548aa2866f261c4e28efd0aba2aa20f6c41d100a212207dc33700de1304303833d03da277c50c85e101f60dda0f6c60700de0cdc35d84c1098a0d4407d851f099217bc757874513a503ee35d855d0b92162c20e841b0ac63ab44558613109217942f680fb03da0b4422082a9004e091c1f1852c8bdf132426c8eaf0bdd0d46311833d0d760d244a08685101220043bf8de5057e147c203841d0ac617c41a591231b160d440a090a68be3188c19e85f113a60e4448b45f18c460f4c1f585f1070e0e445004607866e13042a345ef93a626641948a20866f0cdc0378153098228a452789351d8e25d42b18b4486a343f40e1433780de054c35d84c506a217bc27c841d06a60cec6ee81c3066e184c62588488be3247c654877f1012375a2f7c33d0d76147c2648e8a86a31aec4918a1913420ddc20e841b0ac6295c31090f914860d446ee896b0516175e1838e9286ef1aec28f8dd10992158c1bb44238b6a16cc486437790ca295a037c63500dd09c6292837680df09c403784c1098a2a42037c271098a2aac211806f04e213042628e57141a297c51d919b060629f42178ed3130e18ac147840b22c21ebc3d6877f215632a481c4423898a01bc1388a0d14762714211874f0a63))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321c16b8c5d023602746058169027a335c2768cdb19ba06cc0de8c75199a035c07c86fd020207845f1807f19020d340c381359b7e04d438540f999b609cc0c282731c4a027460581690b12321c09e8cd709da33740de8ccd0366015c5b68c8506c603e2139c7090de2389416b8c5d013a302c0b48589190e04f466b84ed19ba06cc63a80d7090e310479982730c5607845f1807f11a238f46a4814883c31624643809d181605a409e8cd709da33740de8cdb0312320209ec589013a302c04b8c2b026e04f46608fe5188202746058057037a337441f82d718ba025c66884590fd23c0438182af05621ca465086d703fe32cc0f080ec82d30b5c62e809d1816025c0b48cd7185604dc09e8c4119820b144638fd9199a0b743c042c58b12321c37d871119960b1405782e117c50b1616b8c5d0b1237dc64341698b12321c16b8c5d023602dc1628c4102d20b5c62e82c51882162464380b7013a302c22d81b1199a0d8c660813d0832337408d805708b233440e883bf0fe1116e20c8cdd05ae31741628c410b12321c05b805718ea3e8c7fc8cc3200e334422583bf19da0c1c66044198b12321c04e8c0b037a33341b1866f19810b162c48c87016e0b5c62e811b013a302c02b8b6d058a33740d981bd199a0d8c660865b03a21c4c712880319090b1604e8c0b0b12321c20c8c7503620b1220cc1370b12321c16b8c5d0236015c20c8be31642053422583e9113a333a20cc09d1816025c05d8ebd1fd90b5e04e8c0b0b1206dc16b8c4119b6106464342e5889e053a16bc09d181606e466e8589190e015c07482d7016e02bc66b8be3104a0b9466c916709d61782172c589190e025c09987ca85af0b5c04e8c0b0b12321c09081b919ba06dc04b81d11fca13ac276813119b230ac66b42d78b12321c09080e9013a302c0dc8cdd035631d438987150de238d479982d719b2459c2758c570ffd0b5e04e8c0b035616246438e25012e015c0998c2b19ae0b5c00e84a3078a3214170c18919b50b5e2c48c87013a116c605409d813a31d44588cca858b05bc64041358b12321c620812100ae1bcc37f8f33219a3c6c1808489055e0c1c22582d519b2330409e8b1f094502760a08589190e02745b58b670a6e1bac37486f30dfe1c24162820905c231740df811b1e360c041a5863d026a310479990cd05ca233209ac1351982162464385370dd20b14665855b1d5632841708c5d0dd61bfc18082d71e3618f40a0809d037e0d2c0e084c901ae046c3848081015200ec64f88cd028e0c1c218848c8ab70b2c36b448d88961c7c02b802f0fbe1b54196848d0e9a33643cb889d08ba0ebc66741358b12321c29b86eb0dfe0b8462e830105aa04d2170c775058a162464385370dd61bcc6208121219a0abc1708fe502624012170c589190e14dc62081210dd61bcc86682af058a025c17a87cd19823fec6508da30ab235f2162c589190e14dc37487090dd61bcc040809d012e32cc136835f06b21dd4620812101aa433464f8149055e332c1628c5d03761f3466e8cc1099613ac1838cd9003a269a162c589190e310409086eb0de64334374870901aa3ccc3158149085e1bfc5b58b671fb20b842ad8602826b04d41628cca8eeb1dd466547bf85ba0c0209ac135012e0c8a2adc6e90e121bac3798589190e2dac5b38c410242035479990cd1ff6051c0a4842f0fde0d34809430182363c3207cc65b1981025e04b80f882d338b47bf4097812e31d40b48cca81f3025c63a87f3060a22c472d4097812e1fcc038807900ae1624643812710b22f8c07c8cdd060220fc66b84ed029a0fa4402430180ae302c1fd87be81f30c0407c8cda860321645f18589190e025c10d8057107e06e466b8c5d06023a3207cc589190e21645f187f3024e025c18280051cb6061c620821b00e201e402b842119ae03e466783930ab6369242cc7f30b12321c4438cda812f21b44328c7519a21fcc182821b00e201e40e5888d17c6025c605889119ae0ec4746885918b9224603c807104361fcc668888d17c6025c6058057209d025e09380570f7e0ec404b48878396221a446ccdb03961fcc443c3050312396a432ccd110ca21b62c48c8690cb21b466e81b510c921b643281b107fa302a432c1cb0fe60c147f24859836e3f92428ccdb0312332a416c16d18e9209602b8fae8fe708ec66047bf8842335a3bac18719b51c5e32186711a9a1fca2c4cccb0302336a22bc4650591015e02b8cda81330f2c76b405780ae075c6434057898a015c62e84e7013206ac63a84571882048406a858903122f8c057807f1f4607441578cde8b13015c62e809908b706dc640445780ae317404c81b70833061c64040998396015c62e80451816026463a8419030e115c66b84f90a0a071407d82ed1cb5115e0c2818708ae13dc1fd8cdc88af2f8c2738cd902523e6c0a687bf1bf5106660580990396139c7f1841919ae0fec7e08cdd201e13dc8b3441980ae317402284f90a0a337407d916707fa044c3fa409980ae31740ba81ad1901015e0eb8cdb0132335c2828cd909f233742298c870236139c20c8c4101a63dfc37d871103a2015c46a441982e206142c48c748133026466d818517c602640eb8c87016e046c66d84e703a21c4438986fb1c4a115c8058ccf201e334422d8cdd1986106222dccdb02e213dc63a882d19b1) (ReplayFast.packedGroup 6 0x5400b801b09fe13e426c8019112d006e474801b110a005c02180450a8207044548141140e21a200dc1d7002d00660248045187d005e18e8015806a006400d88e10086005c02f801500c60a246c5805704fa2d5c024804315622fba00dc0350032006c0248043002e0d7c032401b8696017c023804300c60a24136401980da006c3d0801880db006c01a806d0f42010c00b804900ca2134264807303ae135c88c814102a6072411e88570cea225c4548823069a0f5c25785b5108a1ebc85f845b11b101ce26484e5008a010c0aa81bf0396221444b84f3117901b682580430092213426f85c90392193411e88a9104623642da915f0fb1019668383f71a05006e00d835f003300d447485bb003222142ae88810ef2232c46c886910ae22f42d785c3104619e412084091ae1006e1af835906a6158c411884510ae26044654019a20a006400d8633211500e61fb8d30806b00d403080650d0600e435e806d0ac622f426f8897110a21a44fb88ca80db13244548957110900e601a84e10d5e00d434e806500c21324271866b055a00e44208839107a01b441d40398c8e011c02282d900e60e3c01c888f081a222a1c7c89b081a2282039c8cf081a22ba01cc07300710be674585e080e70e6c31e840d091a01ca0e4c0470086172413b406580ca072435488e100c21aa445e86a9081a0be2191c7e122650be602f80490086018c434828910460be413e8857068a301a17cc67907a216a42e0805f00c60a244119175048209f417c41c980ca018401a88dd116e072432388d309c2229419184e311263624244887c8647104443041c980c21af2032c6b50d5e23a2030c6b1090500d61c786b1071e01240228035064601842678c4508fa07244444061871e00d4191842700c2103462280491a3a010c61180450e8a11f4613811f08aa22248a2815518f101860308049008601944508e3f0946123461344278d5e0e3a191c89b039305540e44035871e00d426684d10c02222a01ac049008600d43348c26806b14dc1c7845d084e0124022848708fa00d4357888e806b01240218537008a121c23e889306461d1420685a71a3a3a2c01a8827030e33e222ec42700860124022874508ba10346228c691a39117621384310896191c8b087ad0f2e1abc467839b0c72123422e4427916e412401cc5e1007222ca0e4c35f03910e3e1c78483084e134445e844b00c201240218065094621cc4424427890614dc1c788e9117a225c26685ef090e22143118ea71406371c465438f910a0124021854d064622a400d8065071e416421384cf112d109e032806109ce128c0248043008a109c0bd81710381153645e88a90a83010c02281d7227d14de35b86b500921aa445e88e1081a14dc46c85411a3a0e6c44b86690bdd150626784cd112e44ec45445378c821552246c88f091221e2241c0131109116e02480470b8a419222bc5b322a61a32229c5c1226910662668d4a882731141cac63f0d523b52191cc1d108d069678881a50362062a17ccb5b20fd0bae1a68f6c85c310446e042d78482372c19642cd8bce0b32162c62b21fd09ce24489dc84d345cc4ee42058b820f44205840283ff154c1b841e3868a1a620f0c5bf081a3e0c241418380de14620b7c0571ac231fa0b4c5cf06aa45aa09ec35b127d04161df84f71e7103b62a08269058101a606c811520c2115a00bcc11002e060461640179822005c6068ad5180203b403482eb17f103b60318ce5016a323c043805680d301145fe80d3005a046c07682d51e5e379c08082af00d21c02076c017181a012460f804517fa01840318323055e3c0422a813c80d3005c6068047180a0064034866f043a30a4601844303c101a60248c1f008a2ff408c8017181a00146fa83b30279005e023804517fa1864034801701da04145fc40ed83062f4c01580690092307c00d81e3040a05a41d78c1b17ce0e54601853301d905a60348047008a30145fe811d02d2035c5ff816f1821078e0bd8c2c8307060c60841e18406306a034c069002f0abc00c8063002e2fe415881ff180501a60f081e3008a2ff40238c0503c209cc3a3806884e7012460f8c250762011c022861910262ff422c8c2f08aa30a46028221023a00140448df51802140441e8413106d078e6128049183e0114023830505f22ff422c8c2f180a088408e864500d20bfc3a3829b102202240d48c0083c3012460f804517fa1154614806500c2112c22c8bc3185d03b60238c0503c601145fe861903c22fe400b82af1fee1c6c39180ec83c30ac4082cf03020905a611082dd10a904f63378c28826b00746b940f9858e1b5a04ec54d1e89025e38286fb0f4e1c44329849480af0274605809719ae030402b9114812f214404b8e2501f2336416b8c5d0b12321c09a8c75190a23ac22584550fe904d607c8cd90772162464384ef10a22f8c05782d718ba027460581b319ba114c0a7409785ae31742c48c870dfa025c09a87e91e3620b4620413585ae317438980f919b21624643811b013a302c02b845519a220fc66b80b72051025e3898589190e2f8c057809701f233642c48c8705ae317408d809d181607447f284eb037a337204bc589190e2f8c05786fd0e2603e466c82d718ba046c04e8c0b012e07442758cdd036606f463a8ccd19020c0403f82d5069a212c09a40f98b12)) (q (ReplayFast.packedGroup 6 0x149c0298b47045a0b640b38177078a0f245838ab7170a2e2c06b807f0dba402a029c11915ba014402580590a52149c29282110e4a1c9c37580531592066458380d70d82162603f856582ee2ada029c11915ba014c040855582ce2c1a2a6c1fb166d014e029809e8a6b0b5402980590a5214940cb819f160e2b240408535168e0844376809e8a6b0bbc5b781230a2f2b74228c17b17250fe62948525041d0a262ee8288874301ac2854373809a295a128c3d10b8216a43bf87890f6a1f141f78dfd04a2114a188c9d904563f420e6c311039a0daa152c5cd042e350c2fc82770742028c152401589320052121c64f1a8617e41be9074847f3c2c0fd423588a603ac3f041e394023a44506413f8cee2262075c67707ae04fa045c09514bd0136026854d01161f0475f8916811701342a683d71bca286421780eb13a6022c51d849f145e133425340eb95f6245a045c08b122d0136075854d009a18a41e9840b0a6903ae026854d0a66025452f85a50c5243ba026c54d009a03ac52f808b124503ae0268533012b3b0478e404d812a013451c854d094a03ac3478a3a81d728e42dd823503c6245c57d89d2812b0134517854d122e3afc8a187c0809b10bc2a686290a4619dc1e983870b5e39d46bf8d451a2214d43e087c9077213a46f287950e7a11242aa807f01d6013445d80950f461c3424a84512352051a026c54d1a8a1f243ca844901d639d43e08de50e7a01fc1c3842f0c521dbc4038d7f1a220f4c29a8407090e13242d785230cee01341218d5706e6239c11f4373846a145a121cd450f921e5473a87c11bca1cf421786290aaa34441e98535077202cc0158fd30dc2208436a404d8a9a35143e48795089203ac73a87c11bca1cf403f8387085e35fc1e986290a6a02cc01585af0a4619dc02680950e1a15947e986e107f20fd40a387d506e6090c36145658cee148c21783d3070e16bc73a8d7f0a9a18a429a8d450f821f243ca8de50e7a01fc22480eb009a08fe04a870d1bca1cf41e986770ac90256059802b0dc602541fc83f50faa0dcc11f86c48a9b14cc291867712c225ac1e985af1aaa153473a8d450a6a02cc3e087c91bca1e5439e84490aaa01fc06a90cd0dde1bd438386e3012a15961fc814704821f522aac42f070e112409284448a9b35fc4b5427384820a3c1c38acd0e5e1f1c3e0836121a509a62a6855504d20ddc30089e70aca09cc622910913cd15960ed854d0ba21592134c54d03b609a42b2c6af0d522822134c5550a9a159426e837713ce387c3dd82688acb076c354854d13e6159430089e68acb15542adce331cd915562a6863503b61aa44fd454d83b61abc31f854d0992134a2a6c6351dce15342aa860113c91556300854d0b823bb44f090010fc6431c481454d8a9a076c3578eed1c1e3bac4f88e1f1011153631a81db0d5e27e477689eb1c6645822a4c4fd09ee03ea2a0d0d10f261122255cecb09560f4c285453786b22682297c66b17ad143e32884b48a1728642858377142d142e31a85e10c020d0c2d38a0f10623bb409e446382aa13ca0b0c15502c10d0e50c860f14290a761a18d9c809318c414e80491abd0d6e1208256827b293c28584630a620d242858a4d0a62275429b8a4b1236143c2fb813d13360d3416b413d8a6e18fc525891b0cfa0a6c18c835b214a04f417d852f1492082451e85bf0f1a1522287c5370a16293429889d51496246c872899b027a143a29bc50b149a14c44ea86af0ac6291c310891b21ca1fb44cd450b86ee293a231c463149a14dc52786a91a41118e52786351236142c525859b149e1abc231450b8d0615043f186c90a1515062a0827d123515062f085a708a514de52785370bc21504526854d0d5e292c40f85a710121ed448d827d08a515362f08541149a15342b18a470f52246c231c5e10a8229342b18a470c42412429889d5230e43944b1899b074e17c42318ed28a9b14c44ea8a4b103e20043f68d6913362efc48d454190f61aa45258a11123609f420884131996185c67d45378a6e1ac406784fd1ce114de2628a4c8a630cec12487cf068a0d044b1891b13360a341838a4d0c4a39ec40387391146291c2b185591496143e8ce8a488a17166c52645038a060f0432e855108e6399a283c13308b513fe0f888b4864f13ec285850f0a0e00520c1c4fd019d037606e8326802b00540c144f9802a1852181c015060513ce00a853080df005403740fb802a03ea067c015019d008600a80208067005401944b1802a3ab224ec0151f71123600a849c84bb005412e4483802a22aa23ec0151209076600a81d888bb00546ff445b802a3832077c01501dd10e600a89cc886f00545c34427802a15921c7c01510910c7600a859885b3005476142ad802a3a82127c015049d0a9600a82a482b300540ac42a1802a0a82136c0150871072600a872a828700540a1407b802a35b2039c0151c8501b600a8e1880cb005446f4063802a12c2030c0151bf1017e00a84368093005472f4047802a2fda022c0151a8d010e00a8cc6805300540144035802a01ea00dc04300363c0401a40438d7230da01acc5909de31aa00dcc511e0231b200bce6d0822183200ac01500c2005a00ac017227a005200cccb705ba338200ac017002a13148ac8e91106a232c415882303ea1de4411805f00c6238414488b8802b) (ReplayFast.packedGroup 6 0x20e1e188c10196065c583821b025e014c5a885290a4a067c56480ab1fde1bac393820f078e2d1a029c05301062c6c09780648107014c0668b6f00c2020c6328add023a2e3c2838c5b043608c458380bf166d0476029806103962e4c24380fb1029020e02980cd16de04745c7808309ce07dc5cd411d82660192066c2370199020e0298083089604740cc804b0929066656e805300962ab402d83b317120dd429d8c99166e07ec38e871321e632e412f8ac8823b121c029808315ba112c3d2879d0e421dc408e805b0766066208ecadd0396149c292811d073a01540cccb8903f60dd4095cbe7166d020e096806480a7014c095808308962c6c5c58b8f09de0ee405b811d971e053c58d4083823a2b2401d806118ca2b74016805316362e2c0958b8f09de0ee405b808316de012c7a9804b0daa08941108b371f1a2d1a08ec0531636020c5b78265023903462948527022a034435f90d482572e2c0308aad02660f146198ac902560e9408a412b88d60fec5cb40bf8dee07ea029c0c9025e2e2c02982390069014e1dd80531711020e5c58131046e020c46b8e6b078a2e2405f8b1b00a70fdc02940bf971608dc46b83ad0a6a2e3c5c584ef016e06e41728b9681072e2c05f8ac90256020c5c7412b87f62e5c23583f7010b3a745c44083817e2b240648b1b014a04c45c5806109de020c56e83fb172e3a0c15781af1f462c1a041c061155a31946528631057a0eac0914061809602145c78083168e0664098812b170a07e410d821f16a2018403280c9017e03145c58b1b15922adc277885e83f3080456e802d02562e140cc8083168e00fc0428b8f05aa012c294852504221ca40fc823304262d440668b8b077208a436940cd8786033446b4213833207e411982d50a5214940418b4704221c8c1008add005a04ac5c282ed170200fc0428b8f0096417c5c583c311820d9458d41f985aa14a42928083168e0844392871d02562e140cc8131010a2e3c2918b3703f2084c1dc8b8b00ca08ec5a885db04aa2ada109c2d50a5214940418b4704220664100872915ba00b40958b85026200fc02586d3014a1172100c19901062d1c16a85290a4a148c06c8ca51ea20abc59b821d1e5104ae0cc8083168e080456e80d9025608747a88b36840302145c783b701062d1c16a85290a4a042c3b68729042506660418b47010a2e3c16a85290a4a2dbc11082110e4a1d9c0cc8add04022e14117c3b7021508065b78083168e088416a85290a4a0844392871d03322b740fd8b371dc2049a0fdc5290a460ac40fd419996de020c5a38221155a04ac5c28ca5115a1914076412b85aa14a42928083168e0844391803f010a2e3c0258031076e1b1c5c9817b030a2c6c088c0af156d042e293852308860e32041c2f517020bbc5b78517040204440858065171604ac23984351712066405680b31592020c55b412b810a2e3c100810b00ca2e2c1dc844b025608bc17a8b8105de2dbc17b82f3155a14a429385250a46143c1b88ca50aa62b7459b82b103f61c6c3b8839d17120d8c66280c91635080609582ef16de0bdc17982d500962ab4294852304020dc425a8553194a2cdc56e82b103f61c743a1831284030bdc1798aad0c1208040cc8b890782178a100c201171608a605b80ad00a62c6a100c22f0796230458d80a904c62b220ccc085171e0ecc020812b05de2dbc02585290a4606645c28f8d115a2cdc652802f15ba1b441588f06833302145c783b300820b5402585270a4600c47f9805d0e8e1d541c6844306262e8456e412b85de2dbc1128b3702562ab41138b510c120bdc17980850ce2140c5c481e7045e08a4100812d0ace0194619854c810b02140cc8511168e0bbc5b78ee1044a1b5c59b451183320884115c66f16dd06660428add005a04cc16a804b0a5214941158b47007e0844391871103322c6c0898511159202a436383ad0946139c02590f28a23044c0cc8b1b05aa14a4292822b168e084439187110e4a00fc0428add005a04cc025852703562c1c06a86c100fe2adc05d81b703722e045cb805917160f2425180470a2238e2232c3c90a7d0d868278ac883330b54294852504562d1c1088725007e021456e802d0a4e065c58380d503321b02115c2ef05ea2dbc5c08465163604cc1b08b51019208ac75e845b033e2e242a6cb8b0a6b0fdc564451786c22d42232c2f517020bbc163c36316dd07fe05b80b517162d44115845a82572ab41108225168e2cdc17982f703fd049e101802717cd045e10f80ef16a10216042811708a22c6a042c05116de04cc556821b044e08841128b51168e2cdc22d82f305ee32941e682c1171632442328ac9010a048e1fb8b88822f32940288b6f05aa14a429281170e4608445a382f5023b0d8c5c0411780a222b45b7813300961c441b3836316a22e04118845b03762e2c5cb8059816e2f62028c2ed05de3cf4652404b8a52149402c804b16360484093811b15ba2dbc579811705aa0bbc6528b471e4e014208bc04b1636046c579812115ba049c5b78129171e045c55680688097012c1638b6f0256048c08e8b8f15ba2bcc0d18c65172e067c2368ac907fa2e22163c45115ba04943378b8e83330204029c19f15910146294852300a1012e0258b8f024a145a028c2af058e1532025c53515e604745b7811915ba0b54028804b0a52))) (q (q (ReplayFast.packedGroup 6 0x2bcc0038b8502ce2b745c5808300bb149c2928568806300c458d8b8b00ba2b740008af3010a035c2aa4085971600c458d805d15ba018404281670b122c1a042c00115e600f4294852715d61bf4360802b0ac901b60038b8500022bcc01e804b0a52149c36086fd07ee040c5c4844b1d3901760038b8500022bcc02e806d172e000457980d3005a00f429485270fd21bf43608b9302fe2adc03e807f159206cc583406d8002236c579406780962cba030c007170a0004579805d889611540424031971613bc05b83b9000e2e140008af3009607443888771010600be293852508aa0e72003c5270a46001c0138b8f076e08bc1c58add005e009c5c78007172608bc56e800115e614940b88b0701ae05ec58d805d171200c427380fb05aa06140888ff880bb3ff47a780608063001c0138b8f045e2b742938b9300022bcc0b88b0701ae00c401e8529107e37345648ab701021b045c1405580022bcc05b85270a4a112c5d19007171213b42338b9680a705c4583402f97160fa4007cab7030a2e4a003c76d0eca1d5439486e70df2001c1d6805b076e0ed45c78b8b001e2b7401780c1018e2b245b98ab6801f1bec007402f80022bcc2948525026e10dc76b8b6f22262d1a007c00115e63f6400583070455001e0038b1b0eca1bec0008af3001e2e3c0178add026e015405a80b703fe014c5a88b8b168e2c1c01987bf16dd01560188755001e2e3c0008af3007a012c02e8055013e2d4202ac00115e600f402587550062017410d800f171e00bc56e813708b62e2c02a8ac9079a324202ac00f171e00bc56e81370ed21b8401883f7171202640628067156d00be0188755001e2e3c3b286fb00022bcc01e804b0a52149c06986bf00aa0174055809f15922d4403e8ab7018a02b45b78033005e01b2056c00115e608844638b4704c22e0202ac00716361d5437c876d0e4200045798055016a02bc05b8b51156e2e2c019800b16de0abc0fd801f166d02ae0008af3007a012c02e809f16a202ac1328b80815700045798fd905be098c5a3409f844e08aa007c00716361d5437c800115e6003c56e80d3088641ba030c4551879014e057816d156d003e0188765000e2c6c0078b07007705c45c9400f8df60004579803d009614a42938f1b01ae21d4225845502021afc5cb8b8905aa020456481bd1702187c6c38b46800f1d94018803b000e2e3c221800f15b9001e3b6872900c21d543b2803100022bcc01e804b0a52149c00380a5019202f4061805d16a22b2455b8117044e088c03e8b4716de2cdc35f80f901a62b72003c053171604ec3b6872900c21d94018809917120fd40038b9681331d540008af3007a012c1df8ebd0436017405680b9159230cc5a8405382761db439487650ee20004579852501960f242898f0f089630f45c4849d1dae014a030c00115e614941db83b5075e2e3c5c58b890276032c04c849d00a73e2c5a38b6f1d9a2cda01dc7550df20004579803b1e6e2b7201dc7650062003e0008af3007a14a4293817702ce2adc583807f01ae1afa003c00115e600f42948527033a069c5838ac901ae02aa000c00115ba11440034001800e065c583812f00022e1401885290a4e03540cf8ac90076020435f8765045e2e3c5c98509001e3c3c232802f877e048c5c5400f80022e142938031000e065c58380d5033e2b2401d852901021afc3b2822f171e003c3bb8525089611b461e8b88800f00045c280310a52149c58d802f15ba001c5cb81b9035e2b24583803b0152020406a86c10dd23fba017cb1b00022e14030852518ca112c0038b9708d606e40d78475171e2b245838b89076e02a419a87612069001e0038b1b09d600ba003c007160e06b40d78b81172e014c56e80d1013e2e22029c007160e06ac5648001170a014c5c783b71636012c08587670e2643ca003c001170a014c5c783b71636001c56e844302163d0c799400780022e140298b8f076e0184025852518ca112c0038ac9036e2e0405f80d180c2319458d8aad194a18c41d582bd058d001e0308c65000e2e5c0008b8500a62e3c1db8b1b0062012c55685290a4600ec0548ca5055e18c41fe8b8908f211cc1d582c1057a2cdc5b78225047d001e0008b8500a62e3c1db8b1b00c2012c29281b91592001c56e8c65089611d405fc49517121e743b8833480a72c6c0008b8500620184025813300a60e2458380bf172e06e4564803b0152020406840bf8266018402980bf009e2e2205fcb9308ca02fa029cb1b00022e14292844b08d611b45cb8b89075e0cd43b8871100a62e4a04fc1ab07fa2b22029c04b03a201640528e37171500060298b5100022e5c0d181bb013e2c6a000c083000202fe1fa8b8a8107403c5c44001800200be5c780278cd22e6a000c0831636014c5a88061155a04740008b47017e2e240138199044e088c5b78b3703ce0bc43cd82ba804f2ab4292802d005e0acc0958add166e153c01380ed0405066602080b50096149c29286c70ee20e742278b970376027a095c02f025502fe1ba90570a7602fa000c21f000104760298b5101062c6c05a806100962ab402d83b317120dd479890570a762e5c27580bf168e0fe439190d4817f3ea42a881eb06f60de2000c0b50096000456481b7013f0d945c04001807e14a4292820f0e461c9c36386eb0002027a055c0810d7d) (ReplayFast.packedGroup 6 0x41741de8641074600941be82c919c20d9c40a8cca805701fc057802b0062318c08d803d1e363c8437e8701094a38946fa8fd504f6131c665887b1c01018603f80af005600c463180d719fa046c01e85e1029a41c45908ff903a2113424580610e224084678870707ce0e0c0a481470d7e129c1208291041607cc0f2406199fa00c4631844b08aa3a7467940558022015427b8cfe80ab04dc0188c63191a046c02a8cff02e2061463b8be9015e2c840e8844b0e2622742328e2519e238f467d405599fe04dc5f58c8d0062318c0b88c7701ae004409b810519e6121c264811b08963c6c37e8701030a3894384877317d201fc60b8fd51e42051c2db84a50482131c6bd8d7719e230f471e815722a90046646803118c6340402a84e709da13ac67d8cff19fa0f240b88137094631dc22590230022304202acc8d1a02015467f803118c605c463b818517d202bc5908cc31ff2112c679801985aa00c4631866f1b0e006202ec2dd19de1a2c65b40558062388c67e8c8d0062318c08d80971e3631dc027c17119fd00ce0258c8c806300cc680805500ba013c033803108da141467983fd182206ac030403180623234033804b00aa013c225805d09ce00cc67e84f90a3601bc328841b1ef633c484b83b71c61019e027805d006200cc6808cfb0a3e0fd42368cf2809f017401880331a02013c0d58c1107f60ff467d8cf3077a0ea4033806d8a0a33fa033c4f90a3601bc083855f00e5013e02e84e70062323402a8c470066340463b80d5009e012c6cf80610a0a425c0c58e9d1e22019c67940618062063a027c03100ba00cc6808b9f19f6147c1fa83fb19e63044801804f036e0df467780611c71017602a8c47006232340198d0100ba01b403e8c77031603540428cfb016e0fd41fd8d9f19e6304474e80bb212e3d1c7e34085988e012c7d781631b3e0f2484b407d80ba00cc68081ad01c206ac0aa8c110f7a0fec7ff86a519f63acc08a406d80ba00c464680331a0213b42758cfb19fa0f247ef405d80aa00c464680331a02044c03684ed09d633ec67e83c902c601747798c1080db044c0848055006634042f0806d08da01746798c1107ea33ec060838f1a3d01b63219097201e3404679847b07ea10d47f88cfa809702bc054804b17d101a605b83b9029d015609680d9006232340198d01173e3294318806919fa3b4c63286430ce20b242398cf307ea015467d80a5087101a6652812d006200cc6808b9f00da33cc1fa83fd19f630440db8c2b1ab20c54034406d88da400c027837d0a2900c60cb8c77006200cc680819f182200bc0eb83fb19f6032c0418c4701aa33f409280f10de601445f4807d00d9020e7d0909680fb020438584cd029101b60538c4701aa40d467e8c47024a1bcc71a80f1212e315c8078cf28063075c018846d19e600cc680819f00cf0ff460840618cce0ba2018c12f0066065c0308115033e00c402880e91ffe07540c987bd004238dc801884c80c3067c0868c1100bb00cc68083fd009e33ca028c17f19fd00ce0d180328083403c84b4033991a01440198e6100ba06ec677813106ca0194665403383723234608804119e601740dd8cef06ca332c01983f719f50106099805109ce01047e540518082323402e81af18ee06e46088c9f0242311c0288c64808b3384112804480833234030844b08d611d423b8cfd19e604a402083b300ce311c016806d19c2020c03e80e309221e7c18780f4808b0114653408389ce398440a8e5a80fb315484b406d80ce311c2358cfd08ea33cc1d98c8d089601840d781bb18ee33bc0a780d506ca398466580cd212e3cb2033c47708e22e7c06c82c900b9018605481b9182101760dd8d58801f0edc1d9800f19e233cc1c982750aae107a02ac4eb07660b92029c06f0a35012e7888c10808b33841108f8d196d00ee67d8be9027203243b5875f08ba03bc6798cf119fa0fa47a68031988e00be0bd8cfe804f14f4154400f87660edc679837519e1001e11880448003003c0138b8f00c20004579802f15ba034c0038b8509ce2bac382900f00ce0ecc5c4400f80022bcc0178add01a6009c5c7806115d61bf4293852900022bcc0178add01a6003c01e86c1000e2e1401883c31f5e2adc03e8360805f009c0188007170a00045798b8f00c22e4c8288b89076600bc0bd877716361c1478d8052806300c4007c02d0056003c56e40319716001c5c28031172e0fd40414031807606cc018403b80622e2c0008af3159200ec56e80d300da01f455b8173172500c6583809900fe2adc02586f10e12021458d800115e62e2c0038b8500622e3c1e2857f0be617f45c98185201e2b745c48f3307620174222805508b21e3c5cb8de51ad213dc2538ced01be2dbc1b188328097021458d800115e6035c5c580b700622e3c0038b85007a012c37e8fc50602112c74e8b9b171219b41d88b6f06161b4204cc0851636000457980d7007a14a429386c10d8a1c4c37e870d0602021458d800115e6035c5c5804b0afe17f42c08059028e05246da8753094d02160038b8500622e3c1e28b8b00022bcc01e804b0a52149c09d8085160e035c04c8ab7005602cc03f86c1013e2b2405e803504361b441d88082813f000457980d700d902660bf8b92810b001c5c28031171e0f140008af3010a112c7878501172e116404140858002)) (q (ReplayFast.packedGroup 6 0x280400c8e011d2205d40c48187188600647738bed189e31ec78a807f01aa206a06bc6a9055e035a06cc2691395035e13e80570fda034e69d8e830825034629285c3027d0336270815509860d7c70240bd9d82277a00cc6b7003218fc26291690b0e136c34f4019a2b602f4296801900b502fe2ff874d0e91006626280bf017a14b4252915b0d6e1a0c8b4886b0b46026c037804d04fa127c0f18a73048217042058019176a34345b040c38cae021205fc6570d6e021203cc07901cd02f635b84b9093e27d48ad8a850d6e45640eb893512ea07d415a8779151e09f40b740bb953a02240198a72816f45d46a887e2816700cc37240ad9e76055489340558d760152055c639057d02a61e9842f0c46230c34281411012201c3bf879107de100422340a7989e34542218d2c814b190c279409f8b9e36f204ec0130a15026e48f804d126900be0fa802e805b00b46894099899a27d204bc85b097d02264de80890c02268a044c99f012e26ec3118089091202646d089948133133c0444097810e26e42ae89b70c72149443586b50b76022488284c31102267c4a789a9132a2634315828f1d1d02264d88087137205f44de4087937a021c1bb89ba810f021c4de84e31346136c4d8806b133d021e7b389bc810b1264028408381f6148203ec5e91da500ce01985f91a86091c12582a71cc501ce21687f7073612243c3406f951e0134550406d867a0e5a033c3270d79018626784cd14c5016e0268a32808f1aec0eb8055083a106c02380fb00b613e202ecb57181d016e435858b0906157411d8e9500b6063c0c6808706923c44684405b82a606cc0da85c70692026a02cc7790a12033c27b9049090e195c02c84c11522297c51d8a7d085e35ac1cf87ad15461e5c2ab87d11551016628480cf09ee412432b8a7d0982134454840558a42011428f405183ae1364029404b8a0a143403740458a92177c020c183098a13ec27b8549098213f40378ed30ac6004201ec349000d00ee32185ec806b1a04142403386b20a9200ac657002900c614d8242805f16bc06d40279db6242a012c6451595007e3088460803319dc6db401195460134548400f81de09ba005c643003a19c2003c00b0066001c018800f1c46009400580a700a22fa2007c00b014a001c0188c63001e311c7958cff212e05fc5f480b319f614347d0400b800e33f40188c63001e311c069800b003233ec7308cff002212240b5817f18ee2fa457586fd1c4a102446840118062318c0078c4701a60464078800719fa00c4631801108aa33cc225801919f60ee40078c47023200b401e8b9f0dea37d400f8ce101e608841138ca7196e332c0f38551013a009c6a0825b06f1007e0188c63007a003c623802d0232001c67e801919f60ee437a8df50dde1bec008845519e6112c0058cff1cc2007c02b821f196e35d46c340198016139c0038cfd0062318c0078c47006a010467980191822002c273803118c6003c62380d300760114646906f0dde373401740458016139c0208cf3077a3e9a020c0191822002c273800719fa00c4631845507fa3404008803b880e001c67e800f188e425c22183c31f5e33fc2108e7d019635ec645818a806b340471184eb191a032c01d4019800e33f400580191a0213a467d80c109d632340188e2318c6003c62380d3023200b401e8aeb0dfa1c0437880411bea00d484b80f0806b0f0c01a4041800e33f40188c63001e311c0698119091e03c200cc00b000e00646798041034e398201ac21b008a04e401a4041800e33f40188c6308aa03042738007001e311c0188c630077020c79540198016139c00381a7107e3982005c00719fa006467983b3001e311c005803118c6034c46a4019800e003c0058041002300c4631800f1e56311a005c00719fa00c4631800f188e034c08c803d08961154679800b01e21bd400c8ff3002100660188c63001e311c0698119001603c437c87a7000e33f402d84968017001c67e803118c61154679844b001e3a7484b40078062318c0078c470232001c2738055191a012c00c81d10e221c4c37d86f11fb2002c184803a8033001c02a8c8d0096139c0188c63001e311c08c802d007a408400c806d19f500660038055191a012c273803118c6003c6238119076233cc0e887110df61fa47ec844b003101560eb8006807719bc670402f97ba2fa2015cabb1e6500960d38c10800f0f34003401f82fe00ea003c02519f600c4631800f188e034c08c801f1e1e112c08187010cde3c04157803118c6003c6238119007a3384729800700ae02e4113902f024e33c200fc01f18ee3234015866f1c7206d4677402b804a33ec0188c63001e311c08c8d0100b20fec3888c110df606c43f48fd919de112c16d802e803f003c0a0818b191a003c623802519f602dc0188c6301a60464016801f0896040c803870109da34042338cf307ee0224608821b0176123200fc00f188e00c46318ced0056379c72d82af003e394a015c03118c63234670836300b9009600783c9004a00ac0e5804f82c6062a017cced19c100ae79a8c8c804b009462f8cfe804b348443d8db2801f00bc00740119d3a33c2007c0110062318c646804f18ee003c273804b1ff20b542a48cfe801f323400884c900aa013c63b8cff030a2fa40308cfd1cc2003c0188c63173e00ac225845519e6) (ReplayFast.packedGroup 6 0xae1bb8a2e802f002400c83e3002e0ddc2ac8a32802f0abc300804c801b0ddc4e940098056002433b84310156003400b80950d5622043d0834b00da02b417e8269158a2622036c00d1102157401580090156005c31480bf0a1624840368900817f003401580ab012a1e841a588810aba002400b8431099635fc48888ff0c720a3c42180be812b005c157804d0011005e00b83770ac628ca036c28f01bd005e1bb855d001219dc73687ad0ac62a744408a01051e0b1452b400d81560abc015800906ee0034082806d1542005c04a406d805600240828e6d0f5e0ddc05584cb0cee0064291806d1292385c128406d801219dc73687ad08621f4c3d7800d00da036c69489c280db09f40364105805602ac1bb800d055e016c00440ad8a4602b206dc94914162bec550400d801a28e406d8ec113a5036e48b828f001210c433b8559146a149431c85bf0bca1c64315850a801b002473687ad0f5e152c1e985bd055e10c426586770896009433d80d901b612243158d4902063bf41c089c30c8a003206dc00907a6152c73687af14ba0366398877f08223e1c1f5857d0b7e0e042ac894509fe3122055c0d9020a00ac00480db0aba158c055410b809a25fa055c489021602ac4ae410b8912132c1cf8d7912f5036e015810501b200241bb8961002e261206cc1110d5200ac004862d020a044462283471dc6122406c80170a8e036c1ca8057063e09943e18c2904ce2fc200bc4890996005a06cc3471af6122421884cb1da6036448989971462148c3138b7f02150366736839f0f66247c0448e0b177e18dc06c4111868e21ec0158019020a11bc00484890862132c27887bb0f721ed43d58d6b0fb6245c51c857b218d041601580090a1639b43d98e0b1d8204140888bbf04d202f2088c3771245041601580090a16046c0888487023a0414491811711e1047676080bd1316045e3548ed2820b00ac004850b02360d1c73687af0e6204143548241022d046e73687b31c161ebc3c48ec112d623b44aa86a9177e25341ae87f71c2225a2088c0090a1639b46f287b700120444285411790f6268452e84ff1d9d04462658d52821718dc4e7406d8e621ed472c857d226500260368009004a1ad43548a8f126a28a45428411027a39e474c87930af61ed4863406d86ee0024012810500da25d2082c347000d01b60128a85145224d400c82af03ea01b4547841104fa015c7008d61195d01b60128935055e2a1444089f504e63c72004c0250a660414192806d02160ddc49a85630011042e354828f0cf2009449a8a290d6a2a3c085855915160b1409e406d88960414192806d004a1ad43548a8f126a28a44ba827d04820d1c08689af1d9e07c445a87330fd627ba086c24104fa36d43a787b513dd01b62de80250cf644144ba863f0ace15bc3f6815f00d901fe03f8c72821709f43f289ee820b3b0401289f504d2271a081c5630ab22a9a059c4170ba500ae059837700560406012801915060134549402b86ee02cc01580cd803225e2015c0190bc2158c2ac802b1d8227f2015c62b089600640128a610cf20a3c49e8a950a4a18e438c8a990b5600aa059c377003224f40128a830166112c51783470bc2298414e89fd0002033454986270a822dfc0748ee91369033600c8025150628bc2f0910d00561ebc36f8d3c8057006449e827d0f6a156401585d4816700641a3887b153102b631e86291f3900961bb80b30ff200644fe8679003202cc261913b127a29b412080cd004a25e4147886b153217842e085ab15f62a4c2ac8a95145e149416283d10db100962618347015a36bc14d8024819b006449e89b5177e21ac3a78a990f6a45d451740b78cf2170412080b6816744ec26187f9019a0064059892d13d20f8c12085b70cf210241e8886b083e29ec5da85c1020902ce26187f9019a006408080b3020621ac20f846f021628e44e9891712c228cc73b8f630ae1042e1e88e990a962ee45da8aa1123e28042e08241020b41fc2b84103816644ec26180cd10d60064237855902061e243da81050ae203e448b410594721fdc55341038912133c3cc87bb0fa245cc51a40b38202133c3fc80cd110621fc28589df12463c7433c82410b7a18cc2b18a5d01c61f5c83e80b314b1040626187f9019a0d1c0568f3b1b5e21ec2c6880f0856187401281010206220c43f8a5d13be248c83e80e28207148c31389f713a614e448b41019542022448f88c5140223241a680e281f3248c4968165128903d6697869d1a0903be49c8409081a244a071c2410cf21704206827d218e16ac3f187eb0e961cb46a886cd0fba0cb47cf83d107aa0f641b68299052e1b7460b40db8d5218fc6a74081826612ca015c5bf152900261bb801901b619e412080091d2235ec261818102ea06240c380e30b5609f402b80a70ab2380462180ef0822324c6128c7b17da313c5b9808101aa00ac37586e90dfe1c24180814918d60f4c07989bf06b2339c2b38113003229dc2448ced19e903ce2df903b064503be2ac8a2901db078451a40e7860a002a071c24114ba28e454785590b6e03860688aa681bf149434d400986ee002402b827d154100261bb8aa101b609e40538089000e0ddc00440a7860e0baa004c01906b228ac15780191c0234c40c081871e3a3dcc5f280a7046e007400440db86ee282c13e800700ae)))) (q (q (q (ReplayFast.packedGroup 6 0xe664b84e700ca03fc03480c9047230640d3881505b20f046928039185901a6032811f0896015c034849d1a6213a405c8d39034e067461680cb98fa44ac570406980ca03fc6ea8ce90352349a032c065019631bc084810f192e01a467480fd0d6631bc22581bb035a1c5c0b6406980ca31bc08981091b4d0196065864318de042469a8c97025201a40b38065018e030402b8bf3185a0d9468581bb112a217a034cc971a6a112c42780691a61032e637810f0212068c0cb819f1812190c22580cb02ce03f40b586090c5e11ec1c9816d9a6a31f462980d51a2e43241db8f2c82d712743384167879612c20afc0a7052203320acc48905a5055e120833282a3187421e90531b01053e08e809b00de03446bc809880c700d4031824e80cf19d475d40038006019a008c003002105360018d22806f000c01b414780061a5a09fc003233504ee0018e3a8273000c4bb41318006328a097c0031cad04b600186bc8257000c473412780062a8a092c00311c5048e00189ac8243000c4d2411d80062a5a08dc0031501045e00189e68223000c4f9410d80062992082c0031511040e00189828203000c52f40f3800626ca076c0031535038600189c481bf000c53540db800628b206cc00314e9035e0018a0c81a7000c55440d1800629e2066c003138102fe0018a9e817b000c51d40bb80062aaa055c0031295029e0018a088147000c548409b80062a3204cc0031549025600183488117000c4c340878006131a037c003146d01b60018a268087000c4e8403d800624ca01dc003125500be001893a8057000c4a340258006296a00dc043049a097419f83df07c20aac0144019800629f2006c8fd001a18d447b400d91fa180400c800d11f1006600188f311f6158c2d680890c423aa48bb88f4801b000c47d88f100d636ea004c03d00070ddc0018025001221bc2b1809a8013000c4a48019127a248c01289350ffa1ebc70f89168007000c1bb8009017a0d1c00080250032178409e850b001a21bc52e400d8b6e090413e82348013000c1bb80bd048219e4341808b0ac629742d5827d004a04f400c85e10a1615641e980f314b1000e00180091d82003435a80250b7644142b18f73003625b43f389748037006c57d802506ee2a1200dc025138e27b41c381f51eea32b2006c003001a00941bb8a8e801b09f40018ec1001a0024012801b012a28a200dc0250b56006c22987e113ea0f442d58025016e37245338fdd00662a2a00dc2690d5218fc644834b07a216ac05b400d804a00641bb8a82800700346948002801b006c017804d005600342db83d3085e00940368a010ac6282c06c87af007501b6001801b005e0134015800d0b6e0024120806d0ac615740688a9c80db090402682d500da15142ac80ba80db01342db842f01c216dc1e9867704fa03cc2668a9d094e03643d7402f801a000c015801b07a610bc1a3802f048202ac26684a70f5e1eb4398879110de3ba476780e903e2112445a82b680bf0d646ec821500be05440518d66805f0034001802b003619ec0178031120d00ee04c8d6a805f00bc4378a0a805f09f4043402b8006006c004806d12b6044c01585950076040432285bd216a31240f481e70cd60bfa015c113020215646bd85670b2a0074626401b87e2000e006802b005e01bc001801b0c8621bc0538aa70156423c50540ab8b6e090406840a784fa021c4df8049021a241a043c4110b6e16fc2ec87e30f561ff200dc5b707a619dc0048a77068e21ec53d827d01e608f41208d5f13d1000e037802f005600341e9842f00121aa434a91050b0e16f473784c9094e35fc3d787b301121ed4705800314de29c42df82e080071aa400c91050b0e39bc31f86a10d2a107c05584c90d52206434982af00123bfc212800302e2006a037c02f211e0034015802f00de15742db83d30ab2227c0448a0115420d3405b406f87a610bc35491051d4616f426484a71afe1ecc0448e0b015500be043802b001a0024017806f0d52029c4a884cd113e39444be87b31af6382c1a280aa814f18fc35488290ac61f9c4b7406f8216158c4c2402f801a00ac017862b085e19dc053806e81572efc13440a786ee22042ae85630112280454e8bbf1dfa1d32037c02b0c56021c2178677004a0ddc4e1806f02063bf43d687fc810f02ac05f827d009a042c04380a71d822802055c0ab017f174413e86a901a6015a055c02b001a02ac4a9810d1d822562055c27d0c6616f42db83d3085e19dc2ac80d90e761d743c987af1ad602ac4df80f304823b044c740ab8c560c1c78b836f03e213ac7148542805700342db801907a610bc33b862d00560ddc066862b020226d42de85630ab20a3454c8a950a4a16fc77e863b04e2180c3be81f11dca094a036c01914d900ae006800906ee00641a3887b0b6e0f4c33b8a9914da26d401589fd04822efc000882f0e9d00ae00c86430542050439e87af00564344549402b8b7a0562006c019005601b4006800900320f8c35487e70d26002400c83e30d52107c04a895f068e138c30d40958d52151c20987ed000e015c1a38e8480db01b400689d312c209041a3886f000228e42a385ab046901b6004801907c600343488961002f054c150400d9d820abc006801700da02541bb856300b5025604a83771471025606b85470b560904076406d8032) (ReplayFast.packedGroup 6 0x22009c04100562a3c2178013003e188c34388011bca1062015c02b06ba192c16a80410026007c76d88070f2e01bc87390470c02132453184890fa22a1c6a1852f073203fc216845e80df007c217802b0c96188c26984c907ae0d3a015c041003e004c76d88011bca00ac3fe89aa8057007c020802b103a18fc26986010992163c53140419dda0102032c35906a1010600f862300261a1c0208a7b10161b2c8b98a388083004c273812d000e137c00e80b90302107c64a402b80563bb4020402b8082007c311802b0d0e20046f287fd002501862168f8e8083007c3118687100201046f280130ffa2a3a020c6a31416007c009862309ce1a1c40586cb0b6229ec2378d5a8057007c00986230d0e202c365860114c601840f68d5a802700ac00986350082075c037835900c901be0eb84c109ae055428d851d079201e40e44041803e01044e18013141620740428a7a8083270c0a9801f03ae0d4c8478013130a010418380cf19d1019600f8623151e28e42178eaf102e437c84a405f818a0632015c01f15323b6c4008eed1bca2a6453f860100ca3942012c4d903ae0d6402f401f803e180405d401f805603348428025028200ac06680d1014e01bc04d84d107ae12bc3d787ad0f66382c05d864b06ba007c081828f066608f482385cf214a10140d7852f0131007e01580cd06ba009406883a7003e0264211859280df0554012c02b019a02ec0128673023900960468099004a0344267863900e601ba046c08d013600ac06680bb0b9634fa046c02b019a02ec3259047017600ac066835d01a2132c218867d011e3d8479e803101fe08240468098811f139c252808f017600ac066835d0126053c0a3841f025e02546184093817600ac06690a509ce12941ae81a30a5e053a047c02b1dea0332015c08f0176165c04d867701a210c40158637020602b405f8357196a15640a7408f817618d4068811d099e029c33c82d502be18f4012806f085a12243b18073017e156404c408d8736170c04940419bba184c30581d70d02021465a852b038606fc0208f1101b9017e14d819b022619446ec805f045a0c5c0e3848508fe028475e405b8c16184c1f6826e8037054c1a9824d003609242f5808e8037006c02d808706a61e8401481531bba423c126808d006e423c0a98ddd06a6093404686130d0218743058f551961016e1a987a10052054c6ee86130d02423c30e860b049a02347aa81d701f632c401bc127015607d40454029a11e054c6ee8353049a023400d86130b9200a42648ddf0122042c01485c902a6377430984c91bbe006c0488353049a423c145833b011a134402d817b01ee201c39c82490c1600dc45184cd0cae2a4a0bdc17b128503de84781531bba0d4c126808d0b5a1a22014c01b211e054c6ee8353049a02343098028806f0c140058657006e023e2ae908d1be1016e4b8892d134e175c539402986a600a429887a106e500a630380911d5e016a00dc33b211e054c6ee8353049a023430e828b02ba165c713801b00f603dc56385b1099206242d1808f0052064c3318807032e11044b88a43125a21c453941978f2e1ce43c889670cea06642168197136a25e43e98a9283332684491896b14ae0c1c4514197885a45fc2448f0507020dfc1cc8d6f08be18f46f3800d13323b644de419382a60d4c126807b1bba165c847808d024e02ac076808b017a3b64080408d8c160d4c2e482490cc2155c2dc908d01ee10a4046827681f7016407d418f898242b20c2c59f2241060e35d8ce900ae0d9c64b81dd03be0e3a0bfc15b003505f60bd863502e205ec31a894902fa21dc847809111de3d044008de5010a24b4875892282fb18d40bd89490b4e075c48480091246188c7eb88090f6a0214496842d0ac20034322831905360d645d382fb0baa085c2df894482f705f449189170ac611a20bbceed02e718d449781db0d5e24c409e806b12490546726831f02a103d607a8d3082e30534491416f887e0d420b6c7ab0d9245bc20c416b894a021a0b3c5a9053d055e12887ba825f19ac70840dd867203740c6411f87a6373c256410f8cbe0ab2021c04313a5032e76d850a80871804220810f138e010c8bb89cf01961ac4285806b1391043e0218601088210c408f84db139210643d8880b021e273c2b187a91395047e0879049139d032e02180cb138e043e31a89c90086169c743850a8197032c26a89c8819739c426e80c187421102048c091027a030451440918146043c4fa80cb12ea2a3c09e8623029a24d4872824104fa26bc12b8057053607c47cc809106320b32048c0a3021e27d4547813d029a188c49a90e5135e09f47eb88090e6209047cf8091025e28a47e18bc9201e0f946a185bf1515043e87480cb926a028c0878809100e200439887391ad2032c4fa811f150a158c08788011ad2032c4fa828f02ae050412082af012a20243988a8f04fa3e7c0048091025a000c70940cb821e201c39c9085135e0a3418388a3150a032c0518a8f126a18942ac919d1515032e49a80cb210a26ba08fc1f5048240b47db8db0821f355c05140cb851a0c1c4518db881930a3487040c18146158c2c840b9803a00e601c8d3480d31744096800680cb018453f84d114d100e62738065023e00e40e5884f112a0194225881500ae02d488a80c1185a0d9468581b50195)) (q (ReplayFast.packedGroup 6 0x3bd40148031013a023c040409d8066010c1518016810300c40058916802f027401880330086005c1a580811df6245c014808f0015005e01880171332020601980b6802f00c451780cb1002379440387410e7228a40408441002e258431280c908321ff42fd8f2b05cd005e0198017008502060188a2f145200cc43188671002379425487db07b60f7404082930529020631e8031145e28a426585730a1501ae80e8d30806700cc2258031013a28bc2858edb0912201c3cb808100d61f440534033813a110405f80c10066058404340c1819620046b4803113320d341f984410c860274517878b065e2efc403880102821ce40608a2909e6142c4b08623007d030605f809d02d502fe2208031013a28bc0a58a291876142a04ec09d0a16030c22080bf0b4e00c403d85a1145102fe018807b145203ec220850b1dbe43aa053c08d146900c62858623017e18d401886871002379404f80a706ba26443fe8992814f02fc03c809f014e0304271844081830d2c2858329178e010a05fc60108823bb431a85a7017e288c2d0850a817f180406040b7a10a010a05ac0a1038102ce4cc89bf0fee269a057c40d01a10206267844080f7135c0eb912504da091c01184c100f619fc0aa8ef703860704304861d0c2209ac0f78081015e03f41f68519016e146a057c2cb016902060aa818e80f719fc03d84c102aa3bdc304861d0c2202bc05f85190166020205fc07b004602cc08a80b781ee01ca059c66b065502be28e851b079202041ac81c9042a0c6a041c087203a03d2028c7b5228d00ee2d3816d099a10348a4403189c2029a012c1dd015900560aa8086801f03b44bc893d0c0a2a4a005c009210a09f402b803b1d0600241a9815d0676054c6ee860b0076002c0078115017e06fa006c4d90029000e4ef8005124609f4001907d004a290c006813d0062050408f850a8063003409e80251486075c49182410b4e463c2ba8a5700a200c40dc8f60806306fc07f858514b200c42e682170b3901460e281c3014203fc083858514b200c42138b64801b135c2608ef702aa12ec21d80dc8007248c13e800511ca1d641b681cb0006015c00382d71a160a2c0228175030e03bc0e24003800609042d380b7027a0fcc34480eb10010016006800506be0d2c318835300a2023c041890913be001c31180e71bc5020e1a9835f00a20d640068675000a0d2c48489df131e27a44fe86231df218f42168de31012200405983050e6203a4041857d0af222d46f586da8107188c7c8405186a600141af80af000a0d7c0288359018a020c1a9840b008503160eb84d7098201ec0aa84f90a3a008c07b80c501e1020e002835306be0034484808304fa047402b408386a6010c1a981d706b2020c24380cf0b4e277c05489f480a30d4c24c8051015f040c4ef400d800a0d7c1a980d6800b0d7c1a5800d015e023c06a805704ca0014055812501c603b206ac35f001a0352078c1150381035613e80aa815f035413e80d5048216ac273800d06be0d2c095812506b203845df86cf0cca1d3c6b4877f0e621ed43ab825906d202bc1868225017a408420781010bb215ec0b340d5801a0d7c05540b583ae055426b8191038100361af80b506960d6413e85a70d12203436688011ad220243da863112460034096817d065e188c6da8329000e24f40a0857d0b0624b4052800b01220c14217834f06d613b42e940b586be0d2c31880b5124604b47eb8007101a0d64366800d06d20ca4182800b125902d61af834b11ca09043ac80b500ae001c13082650fb20b5c40085f7052e0a446b4835b066207c41b683690272326c0c38cbb041a30b205bc15509ae12ec28583cf016d02d61a582d70522040c29b40b38c463f5c74f8f0480c32d5c86d403f9ad236d4122857d0aee3b443f187590e7e0a441a68675060e358c0e680c91e2e0ae41b480b501aa088c0a4870b0e1e1c34379873501e20a0c03080b31e4237d401f82e28273203436688011ad20cb41b4828b1c9d004e8948012803f174400f401b8036004a097c183002500a60148012825b17440b8411d8ba23432029c5d100a5000e2e88002808f011c009405580aa004a04bc0970025046670a801280fb01f4009405980b2004a028c5d100a1042e2e882888097174402541038ba2053207dc657002503de2e8914a81df174419040dd8ba207f2068c5d10271033623e8012818b174468d40bf8ba2310a05dcd0f002502b61c78012814f4124009409f8f42004a04dc58b002502662ab80128127158c009408f8ba204b2046c55d00250216143801280f31abc00940738d76004a037c56d002500f62b580128077174469d402f883a004a00fcbc7049205a42e7801f1a760c44300815d005e054c77a81151c0d00be621801f86ae05a400f81a70b2e32d4037801300f201cc13e8547010a00f4017855b007502160098173103e202440087b51bca4584778892680f3004c077840d081604e451184411b561f62039ccb5083e054c039808719a501ce671806f1a76057477a81151886381a037c5cf0c9100b608c802c80831ac409f401ba10a006a00fc355013d004e00f801300821ac452e4041803e004c89e8a5c803f01bc0098a4100e6007c0208e0f00260d0a039c0130bc101be300801314b901060208013027901060098eed14b900ae1ac816f215e) (ReplayFast.packedGroup 6 0x4e000801b001e00e40058c950002004c040815500ee00ac00f80710142021406380b518ca0454046818b0046039425b82190309007e007800b0072445464a40138016003c01c8c95102a004a002c01f0009024600f80b2806f007c01b408f803e0242045c01f01f1004600f8010809b007c0264083803e2502040c01f0dbd01fe00f8f1c80fb007c5e84079803e049a037c01f134101b600f89e880d7007c4b84069803e1392033c01f134d018600f810080bf007c0704019803e006202ec01f01ad016e00f80d280af007c0554053803e028a028c01f0115013e00f89588097007c4964043803e2802020c01f14e500ce00f896a804b007c4914021803e277a00ec01f1485005600f8a58802700b4007803900163254000803d02c601bc0498077222a028400e801501760aa41238012802b000404d80090c62021c00a913f028612cc32c82cc803b1ab40008093192a01f404a82070caa0172005c0330072000404d800f02aa002c24d801d014a10cc1c2866f0c36016c027400b804a000450281550cde00e46b980ad026644fc0e1826b005a04dc0d281890042406c0498017094a003c00d8d5d012e025430e82af05a207c40058041190613b40284041803e03848ae8088804b0004019815500763d1c01e8024807700040468160807300b40c080068067021c0164031832a0234626402d801e00b4018842103aa225409a80068063000401e402d8002003c42981d303aa02b2013c387002d003e00f80ed003e000400d89fd003e17843118027001e256c4da90e50085009e00f800f0bc20004013802d06b2023479e820900622a5402186a71df100c600f8a6c805b007c000801b13fa009c00f85e1136a20745364027803e03b2007c0010126007c2f08a93002e0e1c007402585b2072200fc00106be027a006c1df0049002e68c8bf507d234ca001c01b00030034001810300020034055801f01ae00e4005401f80020c94019400d8002007c0184005803213440484003800200cc000801f02010006020911d10121ed400080270b4e02440018e8721e2010a001c001000a00e4020911d10121ed42d380030bc2464c22940058082000401385a701220034002802d0bc23dc401d883107fe10ac2438a4307321202016c001004e0244002800d008244744008de522c20c0c5214005801a0b5401380010122010488e88090f6a1dfc2d381031d16001c264800b005a39140588004805b169c74584c90b4210bc1eb81d700a6121c4538017081632fc8c4816701520a0413f8b57009600b46128337036e31aa006c001004e02442d3800d02063a1c0058042801b010488e88090f6a003477885e0801b010488e8807000225ac4d080270122013452b85c103ae156452c80671e12290c006840717b5010e0be893c808300042d385f50c4618940208f71008625ac00185e0808700e43128623000225aa020c623004e04f2002c113032a2d62000c041000a009c02185c1003e19d4004809502ee1ac4000897313d6355c12088091bc2005a021c041000a007c00486b10b4e18fc26984c905f1010600b801f0822139c0028027012a0102002c005004e173c30080430b4e1a241c888088087169c65a85e114c2188c8b584c91f2e169c34488090f6a43c40bb4041810e407467b40279dda009c03d808f00d2010c020805f00c2015a02fc15500d6001402f817900da08e470d406d829601ec0aa80a1037e0d44632405f8216075402f406b8c26187418e84bc80c309f47f04041808601ec0478040808701ec047802700d20abc0aa84a5030206240c38043203a014663d8c9317de01fc62740438816005a020c07b00d5009e03d802700123bb4047402780f60554252801f011e01a4005835302fe06040c48187002e009c80e8fe110122fbc6498c4f18f61dfc3da84151e3d00e60028efa806700c406b86790066139c02080390032407426780170822040424491731762055a01cc041006600c401c843309ce023c06b84df21ea407409d8c950eb606845d74039806200cc273808f0082139c043803880830104019803109ce023a020c0410066139c0588006808300c401984e7011e00c401984e7015609f47a38d731c36015a019c5c1006203b401980d702760384148807b0146005c2d48041003210c420584d10202005c1e98d3d10ba1ebc3d987891c16100c7b28b56808301040614033802e00c4076807b0146010c0a0830300320f4c01984d1182a36b4257404386b203b403d80a303ae42dc00c803309a230543c287ab1a7a0402019c3990736350c0694031806218d430090a509921384019811b01be10c400b8e1f0f5e04c2019c0170c0218d401880af214a13841e884c904d200cc00b85a9228d00ce2d487e30fc21eac3bd8783182a08141cc8d43006603640868dc900c100ce73687f7020900c677686350062046c300810d099e005c208812300660442018c6350c0200c426884cd01bd00c63008031022e048431a801701be1044019c34d010500c600b86350b5200c40798e6d00a21eba018c01704d218d41a680af0105005e00b80bd006218042204031802e00c406d80bd0066010c270806d02b2142a021c0170062036c05e8033099e40740578c451a5612242854033802e02f403c801703b602f2018c0170c6a02f200bc01700f600cc021801702b6))) (q (q (ReplayFast.packedGroup 4 0xd04167803500c60542011c001001e004476d88070f22024c021801f9cf2005a00cc0111216009400088011ad201bc0088bbf00520082005c0030022003c005808f0896005c2d98eeb101220043bf8de51ad2133480b80131aca13d42558129209a124c0378021039e05143cf8bbf1f65004e61d800e80170004321815509e6005c001809300223bac4008d6910121dfc007807f00163adc0218bbf0111002e00885b30026410a004c06700962efc03640078002006c00080090016001c04684df0022003c00b8eeb1012200440587891ad21b2c0458091177e01b48b9802080130024005800709be0192003c00f000e007c04380b88013000400d800880230004049807900ae148c008805f005600640308627085a2dfc00080228057190c0158057005a012402e402d80c2190c008805f177e1d443d8802d08c6014a016c00101f61ff4007402b800201e402886290022017c01b80571e2e1cdc6b48bbf0047006c02e401f80d2002a008c0610022007c03d800e803f000400f8019002e27dc03c81650132016a00fc03b0023000400f80930021007e00f895b0031007e22580050002014c04980171afe01e2009c91f070e0092005c001001e00b401c800b192a004c3218031022604241e580cd084201c4050808d023206b404387fb1f09) (ReplayFast.packedGroup 3 0x23a001c007000643d40aa810e80130094004801d0006002c4ad80328017000c00590850041002e000809300f900260088009004a355c4048789001e005c00087f7011a0052004c003004a00cc81e802100221f644008017000200442da808d05860052001c0010016004400780191db6201c3c8800300ce024c00f80888007000400c800b0006006c00080111db6201c39c88010c4619d40418009103a10b402787d30126010a004c0010022003c035806d069a0fcc8728e9b007e024c02680408007004400c8edb100235a4005802300060022011c001000e00440078edb100e1e44311881d1e0a03a4049802302a6)) (q (ReplayFast.packedGroup 2 0x40068054800b000c25080010006077403a807301f60154023800900f63e64022800700090026001800100aa011c7cc812e800b001467540078002000c01e81d9019d000e00880091db6202c3658003001e45cc00b40038012000c00380410022003c0138457002d001e00080928007002400880030026) (ReplayFast.packedGroup 1 0x60004002803d000e19bc02c80cd025d001e0008003000e00bc05640078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27260 : (runProg 6 (evenMask 217) (s27260,get4 s27260 0) p27260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h63 h64 h78 h79 h86 h87 h96 h102 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R Z5576 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u39 Z2000 39),(R Z6945 u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z186 1),(R (R Z4586 u63 63) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),Z5821,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2239,Z7416,Z2239,Z2239⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z5105 u86 86) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1392,Z6234,Z1392,Z1392⟩,⟨Z2487,(R (R Z7767 u30 30) u64 64),Z2487,Z2487⟩,Z3427⟩,⟨⟨(R u78 Z694 78),(R Z5411 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,(R Z6533 u30 30),Z1712,Z1712⟩,(R u53 Z2732 53),Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4187 u63 63) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z5679 u63 63) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z7023 u46 46),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4636,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 Z1271 121),(R Z5859 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2287 124),(R Z7511 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3259⟩,⟨⟨(R u4 Z557 4),(R (R Z5152 u86 86) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),Z6318,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2506,Z7824,Z2506,Z2506⟩,Z3495⟩,⟨⟨(R u79 Z737 79),(R (R Z5472 u63 63) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1805,Z6570,Z1805,Z1805⟩,(R u117 Z2752 117),Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4356,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5757 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2145,(R Z7117 u64 64),Z2145,Z2145⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u68 Z367 68),Z4676,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z6014 u46 46),Z1322,Z1322⟩,⟨(R u78 Z2378 78),(R Z7642 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3319⟩,⟨⟨Z599,(R Z5181 u86 86),Z599,Z599⟩,⟨(R u78 Z1532 78),(R Z6386 u46 46),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u116 Z2602 116),Z3575⟩,⟨⟨(R u79 Z753 79),Z5504,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z6674 u46 46),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u53 (R u39 Z2809 39) 53),Z3775⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4508 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1160 87),Z5789,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2215,(R Z7244 u46 46),Z2215,Z2215⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z424 65),(R Z4720 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z6138,Z1361,Z1361⟩,⟨(R u79 Z2443 79),(R (R Z7696 u30 30) u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3375⟩,⟨⟨(R u79 Z639 79),(R (R Z5362 u63 63) u102 102),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1611 32),(R Z6477 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u124 (R u116 Z2701 116) 124),Z3620⟩,⟨⟨Z811,Z5551,Z811,Z811⟩,⟨(R u117 Z1917 117),Z6823,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2894,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5582,Z917,Z917⟩,⟨(R u39 Z2032 39),Z6976,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z208 65),Z4592,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5830,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2243,(R Z7443 u64 64),Z2243,Z2243⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 Z526 79),(R (R Z5114 u63 63) u86 86),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1396,(R Z6254 u30 30),Z1396,Z1396⟩,⟨Z2493,(R Z7790 u64 64),Z2493,Z2493⟩,Z3443⟩,⟨⟨(R u78 Z698 78),(R Z5419 u102 102),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1734,(R Z6541 u30 30),Z1734,Z1734⟩,(R u117 Z2738 117),Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4275 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5686 u63 63) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2082 u102 102),(R Z7030 u64 64),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z339 4),(R Z4648 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5868 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),(R Z7535 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u4 Z564 4),(R Z5159 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1461,(R Z6334 u46 46),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7833 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3505⟩,⟨⟨(R u79 Z741 79),Z5482,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1816 u103 103),Z6634,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2756 53),Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5763 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2161 u46 46),(R Z7141 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z377 68),(R Z4691 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1330,(R Z6061 u30 30),Z1330,Z1330⟩,⟨Z2401,(R Z7649 u30 30),Z2401,Z2401⟩,Z3331⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5189 u63 63) u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6410 u30 30),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R Z2635 u52 52),Z3589⟩,⟨⟨(R u79 Z757 79),(R Z5525 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1862 68),(R (R Z6697 u46 46) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u87 Z2836 87) 117),Z3782⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4512 u63 63) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1165 87),Z5798,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2221,Z7280,Z2221,Z2221⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨Z440,(R Z4732 u63 63),Z440,Z440⟩,⟨Z1370,(R Z6166 u64 64),Z1370,Z1370⟩,⟨Z2459,(R (R Z7729 u46 46) u64 64),Z2459,Z2459⟩,Z3384⟩,⟨⟨(R u78 Z681 78),(R Z5377 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6490 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u124 (R u116 Z2707 116) 124),Z3635⟩,⟨⟨(R u65 Z845 65),(R Z5558 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R Z6847 u30 30) u64 64),Z1937,Z1937⟩,(R u116 Z2902 116),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3910,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5664 u102 102) u106 106),Z941,Z941⟩,⟨Z2044,(R (R Z7000 u30 30) u64 64),Z2044,Z2044⟩,(R u121 Z2937 121)⟩,⟨⟨Z228,Z4614,Z228,Z228⟩,⟨(R u57 Z1248 57),(R Z5837 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2264,(R Z7467 u64 64),Z2264,Z2264⟩,Z3204⟩,⟨⟨Z535,(R (R Z5133 u86 86) u102 102),Z535,Z535⟩,⟨(R u32 Z1406 32),(R Z6278 u46 46),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2497,Z7800,Z2497,Z2497⟩,Z3469⟩,⟨⟨(R u78 Z702 78),(R Z5446 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1761 u102 102),(R Z6550 u30 30),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2742 117),Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4310 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5694 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),Z7038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u4 Z346 4),Z4658,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,Z5974,Z1302,Z1302⟩,⟨Z2322,(R (R Z7563 u46 46) u64 64),Z2322,Z2322⟩,(R u124 Z3296 124)⟩,⟨⟨(R u68 Z580 68),(R Z5168 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),Z6350,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7839 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩,⟨⟨(R u79 Z745 79),Z5488,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1825 4),Z6653,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2760 53),Z3739⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4400,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1079,(R Z5770 u106 106),Z1079,Z1079⟩,⟨Z2195,(R Z7166 u64 64),Z2195,Z2195⟩,(R u121 Z3041 121)⟩,⟨⟨Z387,Z4701,Z387,Z387⟩,⟨Z1338,Z6078,Z1338,Z1338⟩,⟨(R u39 Z2412 39),(R Z7672 u64 64),(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3351⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5323,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u79 Z1591 79),(R Z6453 u30 30),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u116 Z2649 116),Z3595⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5530 u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u53 (R u39 Z1874 39) 53),(R Z6708 u64 64),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,Z2859,Z3787⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4562 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1178 87),Z5803,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2228,(R Z7306 u64 64),Z2228,Z2228⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z462 u14 14),(R (R Z5092 u86 86) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1377,Z6186,Z1377,Z1377⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7747 u30 30) u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3413⟩,⟨⟨(R u78 Z685 78),(R Z5389 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),(R Z6494 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2721 53),Z3642⟩,⟨⟨Z864,Z5562,Z864,Z864⟩,⟨(R Z1949 u46 46),(R Z6877 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2909,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4126 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R (R Z5671 u63 63) u102 102) u106 106),Z967,Z967⟩,⟨Z2056,Z7013,Z2056,Z2056⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z254 u14 14),Z4622,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5849 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2274 124),(R Z7487 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3208⟩,⟨⟨(R u4 Z548 4),(R (R Z5148 u86 86) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1424 124),Z6306,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2502,(R Z7816 u64 64),Z2502,Z2502⟩,Z3485⟩,⟨⟨(R u79 Z733 79),(R (R Z5453 u63 63) u102 102),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1765,(R Z6558 u30 30),Z1765,Z1765⟩,(R u117 Z2747 117),Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4336,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5704 u63 63) u102 102),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u121 Z2126 121),(R Z7081 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z353 4),(R Z4670 u63 63),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1313 u30 30),(R Z5990 u30 30),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2344,Z7599,Z2344,Z2344⟩,Z3304⟩,⟨⟨(R u68 Z589 68),(R Z5174 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z6362 u30 30),Z1496,Z1496⟩,⟨Z2585,(R (R Z7850 u46 46) u64 64),Z2585,Z2585⟩,Z3566⟩,⟨⟨(R u79 Z749 79),Z5495,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1836 4),(R Z6659 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2780 117),Z3759⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4480 u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1100 u30 30),(R (R Z5782 u63 63) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2207,(R Z7201 u64 64),Z2207,Z2207⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨(R u65 Z415 65),(R Z4708 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,Z6122,Z1346,Z1346⟩,⟨(R u79 Z2434 79),(R Z7681 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3357⟩,⟨⟨(R u78 Z633 78),(R Z5339 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6466,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,(R u124 (R u116 Z2694 116) 124),Z3615⟩,⟨⟨(R u79 Z791 79),(R Z5546 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z6763 u64 64),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,(R Z2883 u64 64),Z3805⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4576 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,Z5812,Z1182,Z1182⟩,⟨Z2235,Z7385,Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z472 78),(R Z5098 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1388,Z6214,Z1388,Z1388⟩,⟨Z2482,(R Z7756 u30 30),Z2482,Z2482⟩,Z3420⟩,⟨⟨(R u78 Z690 78),(R Z5402 u63 63),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1694 65),Z6514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2726 53),Z3671⟩,⟨⟨Z887,Z5568,Z887,Z887⟩,⟨(R u39 Z1985 39),(R Z6900 u64 64),(R u39 Z1985 39),(R u39 Z1985 39)⟩,(R u57 Z2920 57),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,Z5577,Z914,Z914⟩,⟨(R u39 Z2001 39),(R Z6958 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4587 u63 63) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1205 u23 23),(R Z5822 u63 63),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2240,(R Z7422 u64 64),Z2240,Z2240⟩,Z3158⟩,⟨⟨(R Z515 u15 15),(R Z5106 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨Z2488,(R Z7781 u64 64),Z2488,Z2488⟩,Z3428⟩,⟨⟨(R u78 Z695 78),Z5413,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1717,(R Z6534 u30 30),Z1717,Z1717⟩,(R u53 Z2735 53),Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4188 u63 63) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5680 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2079 u102 102) u103 103),Z7024,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4642,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1274 121),(R Z5862 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2290 u106 106),(R Z7521 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3260⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5156 u63 63) u86 86) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1441 u96 96),Z6322,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7827 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨(R u79 Z738 79),Z5475,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1813 u103 103),(R Z6614 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2753,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4366 u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5760 u63 63) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2151,Z7119,Z2151,Z2151⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u68 Z371 68),Z4678,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z6026 u64 64),Z1325,Z1325⟩,⟨(R u78 Z2384 78),(R Z7644 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3321⟩,⟨⟨Z618,(R (R Z5182 u63 63) u86 86),Z618,Z618⟩,⟨Z1533,(R Z6398 u64 64),Z1533,Z1533⟩,Z2611,Z3582⟩,⟨⟨(R u79 Z754 79),(R Z5505 u63 63),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1857 68),Z6678,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 (R u39 Z2818 39) 53),Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4509 u63 63) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1161 87),Z5792,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2216,(R (R Z7256 u30 30) u64 64),Z2216,Z2216⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R u65 Z427 65),(R Z4729 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1362,Z6146,Z1362,Z1362⟩,⟨(R u79 Z2446 79),Z7699,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3376⟩,⟨⟨(R u79 Z640 79),(R Z5374 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1612 32),(R Z6478 u46 46),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u124 (R u116 Z2703 116) 124),Z3629⟩,⟨⟨(R u1 Z814 1),Z5554,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6828 u64 64),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z2895,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R Z5583 u63 63),Z919,Z919⟩,⟨(R u39 Z2033 39),(R Z6981 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z212 65),Z4596,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R Z5831 u63 63),Z1235,Z1235⟩,⟨Z2244,(R Z7447 u30 30),Z2244,Z2244⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z529,(R (R (R Z5128 u86 86) u102 102) u106 106),Z529,Z529⟩,⟨(R u32 Z1399 32),Z6262,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2494,(R (R Z7793 u46 46) u64 64),Z2494,Z2494⟩,Z3445⟩,⟨⟨(R u78 Z699 78),(R Z5421 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1735,(R Z6545 u30 30),Z1735,Z1735⟩,(R u117 Z2739 117),Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4290,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5687 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R Z7031 u46 46),Z2083,Z2083⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z340 4),Z4652,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5871 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),Z7540,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3292⟩,⟨⟨(R u4 Z566 4),(R Z5163 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,Z6338,Z1464,Z1464⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7834,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨(R u79 Z742 79),Z5484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u103 103),Z6642,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2757 53),Z3735⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4388,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5764 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2189,Z7155,Z2189,Z2189⟩,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z378 68),(R Z4692 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,(R Z6062 u30 30),Z1331,Z1331⟩,⟨Z2402,(R (R Z7651 u30 30) u64 64),Z2402,Z2402⟩,Z3337⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5192 u63 63) u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,Z6422,Z1553,Z1553⟩,Z2639,Z3591⟩,⟨⟨Z758,(R Z5526 u102 102),Z758,Z758⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z6698 u46 46) u64 64),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u117 Z2843 117),Z3783⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4554 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1172 87),Z5800,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2222,(R Z7282 u64 64),Z2222,Z2222⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨Z450,(R (R Z5076 u86 86) u102 102),Z450,Z450⟩,⟨Z1372,(R Z6168 u64 64),Z1372,Z1372⟩,⟨Z2461,(R Z7731 u64 64),Z2461,Z2461⟩,Z3385⟩,⟨⟨(R u78 Z682 78),(R (R Z5381 u63 63) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6491 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u124 (R u116 Z2709 116) 124),Z3637⟩,⟨⟨(R u65 Z849 65),Z5559,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R Z6868 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u116 Z2903 116),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u23 23),(R (R Z5665 u102 102) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2045,(R Z7008 u64 64),Z2045,Z2045⟩,(R u121 Z2938 121)⟩,⟨⟨Z244,Z4616,Z244,Z244⟩,⟨(R u57 Z1250 57),(R Z5842 u63 63),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2266 u60 60),(R Z7478 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3205⟩,⟨⟨(R u79 Z538 79),(R (R Z5134 u86 86) u102 102),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1418 u60 60),(R Z6290 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2498,Z7805,Z2498,Z2498⟩,Z3470⟩,⟨⟨(R u78 Z703 78),(R Z5447 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1762 u106 106),(R (R Z6553 u30 30) u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2743 117),Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4311 u63 63),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5697 u63 63) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),Z7042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z347 4),Z4660,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1309 u30 30),Z5982,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2325,(R Z7577 u64 64),Z2325,Z2325⟩,Z3298⟩,⟨⟨(R u68 Z581 68),(R Z5170 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),Z6354,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,(R Z7841 u64 64),Z2560,Z2560⟩,Z3534⟩,⟨⟨(R u79 Z746 79),Z5492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1827 4),Z6654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2761 53),Z3741⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4408,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,(R Z5772 u106 106),Z1082,Z1082⟩,⟨Z2196,(R (R Z7169 u46 46) u64 64),Z2196,Z2196⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R Z6098 u64 64),Z1339,Z1339⟩,⟨Z2428,(R Z7674 u46 46),Z2428,Z2428⟩,Z3352⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5326 u63 63),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z6454 u30 30),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,Z2659,Z3596⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5531 u63 63) u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u53 Z1879 53),(R Z6730 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z2880 u52 52) u64 64),Z3789⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4564 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1179 87),(R Z5806 u63 63),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2230,Z7337,Z2230,Z2230⟩,Z3105⟩,⟨⟨Z464,(R Z5093 u86 86),Z464,Z464⟩,⟨Z1381,(R Z6193 u30 30),Z1381,Z1381⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7753 u30 30) u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3415⟩,⟨⟨(R u78 Z687 78),Z5390,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1680,Z6498,Z1680,Z1680⟩,(R u53 Z2722 53),Z3645⟩,⟨⟨Z865,Z5564,Z865,Z865⟩,⟨(R Z1950 u46 46),(R (R Z6880 u46 46) u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2916 57),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4169 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R Z5673 u102 102),Z970,Z970⟩,⟨Z2073,(R Z7015 u64 64),Z2073,Z2073⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4624,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u121 Z1265 121),(R Z5852 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2276 124),(R Z7500 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3209⟩,⟨⟨(R u4 Z551 4),(R (R Z5149 u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R Z6309 u30 30),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2503,(R Z7819 u46 46),Z2503,Z2503⟩,Z3488⟩,⟨⟨(R u79 Z734 79),(R Z5465 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u39 Z1782 39),(R (R Z6565 u30 30) u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u117 Z2748 117),Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4340,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5707 u63 63) u102 102),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u121 Z2128 121),Z7107,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z361 68),(R Z4671 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,Z5998,Z1316,Z1316⟩,⟨Z2345,(R (R Z7629 u46 46) u64 64),Z2345,Z2345⟩,(R u124 Z3307 124)⟩,⟨⟨(R u68 Z590 68),(R Z5176 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,(R u116 Z2598 116),Z3568⟩,⟨⟨(R u79 Z750 79),Z5497,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1848 68),Z6662,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2781 117),Z3761⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4488 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1156 87),(R Z5784 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2208,Z7221,Z2208,Z2208⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z418 65),Z4714,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z6126,Z1347,Z1347⟩,⟨(R u79 Z2437 79),(R (R Z7684 u46 46) u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3359⟩,⟨⟨(R u78 Z635 78),(R Z5356 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 Z1597 87),Z6469,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u116 Z2696 116),Z3616⟩,⟨⟨(R u79 Z793 79),(R Z5547 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u53 Z1888 53),Z6781,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R Z2884 u52 52) u64 64),Z3806⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4582 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1193 32),(R Z5813 u63 63),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2236,(R Z7387 u64 64),Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z478 78),(R Z5100 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1389,Z6222,Z1389,Z1389⟩,⟨Z2483,(R (R Z7758 u30 30) u64 64),Z2483,Z2483⟩,Z3422⟩,⟨⟨(R u78 Z691 78),Z5403,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1698 65),(R Z6518 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3672⟩,⟨⟨Z888,Z5570,Z888,Z888⟩,⟨(R u39 Z1986 39),Z6914,(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u57 Z2921 57),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u86 86),Z5579,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u39 Z2003 39),(R Z6970 u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z206 65),(R (R Z4588 u63 63) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1215 87),(R Z5827 u63 63),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2241,Z7428,Z2241,Z2241⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z517,(R Z5107 u86 86),Z517,Z517⟩,⟨Z1394,Z6250,Z1394,Z1394⟩,⟨Z2491,(R Z7783 u46 46),Z2491,Z2491⟩,Z3430⟩,⟨⟨(R u78 Z696 78),(R Z5414 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1723,(R Z6537 u30 30),Z1723,Z1723⟩,(R u53 Z2736 53),Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5683 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z7026 u64 64),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u57 Z2953 57)⟩,⟨⟨Z334,Z4644,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5864,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z7528 u30 30),Z2295,Z2295⟩,Z3261⟩,⟨⟨(R u4 Z561 4),(R Z5157 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6326,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7829 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨(R u79 Z739 79),Z5479,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1814 u103 103),(R Z6626 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2754 53),Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4368 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5761 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2157 u46 46),(R Z7127 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u68 Z372 68),(R Z4689 u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R Z6028 u64 64),Z1326,Z1326⟩,⟨(R u78 Z2390 78),(R Z7645 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3323⟩,⟨⟨Z619,(R (R Z5186 u63 63) u86 86),Z619,Z619⟩,⟨(R u78 Z1536 78),(R Z6400 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2613,Z3583⟩,⟨⟨(R u79 Z755 79),(R Z5508 u63 63),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1859 68),(R Z6686 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2833 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4510 u63 63) u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1163 87),Z5794,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2219,Z7259,Z2219,Z2219⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨(R u65 Z428 65),(R Z4730 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z6150,Z1363,Z1363⟩,⟨(R Z2448 u103 103),(R Z7704 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3380⟩,⟨⟨(R u79 Z641 79),(R Z5375 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1614 32),Z6484,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u116 Z2704 116),Z3632⟩,⟨⟨Z833,Z5555,Z833,Z833⟩,⟨Z1928,(R Z6838 u64 64),Z1928,Z1928⟩,(R u116 Z2897 116),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u23 23),(R Z5586 u63 63),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u39 Z2038 39),(R Z6991 u64 64),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z214 65),Z4600,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z5833,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,(R (R Z7452 u30 30) u64 64),Z2247,Z2247⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 Z531 79),(R (R Z5130 u86 86) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 Z1400 32),Z6270,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2495,(R Z7795 u64 64),Z2495,Z2495⟩,Z3446⟩,⟨⟨(R u78 Z700 78),Z5425,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1736,(R Z6546 u30 30),Z1736,Z1736⟩,(R u117 Z2740 117),Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4293,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5691 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z341 4),Z4653,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1282,(R Z5914 u30 30),Z1282,Z1282⟩,⟨(R Z2320 u46 46),(R Z7545 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3293⟩,⟨⟨(R u68 Z574 68),(R (R Z5164 u63 63) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R Z6346 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7836 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3528⟩,⟨⟨(R u79 Z743 79),Z5486,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R Z6650 u64 64),Z1818,Z1818⟩,(R u53 Z2758 53),Z3737⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4392,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z5766 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2193,Z7160,Z2193,Z2193⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z379 68),Z4693,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,Z6070,Z1336,Z1336⟩,⟨(R u39 Z2403 39),(R Z7659 u64 64),(R u39 Z2403 39),(R u39 Z2403 39)⟩,Z3339⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5317 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R Z6446 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u116 Z2645 116),Z3593⟩,⟨⟨(R u32 Z777 32),(R Z5527 u102 102),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z6700 u46 46) u64 64),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u117 (R u87 Z2845 87) 117),Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4556 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1176 87),(R Z5801 u63 63),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2224,(R Z7286 u64 64),Z2224,Z2224⟩,(R u124 Z3097 124)⟩,⟨⟨Z456,(R (R Z5078 u86 86) u106 106),Z456,Z456⟩,⟨Z1373,Z6174,Z1373,Z1373⟩,⟨Z2463,(R Z7735 u30 30),Z2463,Z2463⟩,Z3388⟩,⟨⟨(R u78 Z683 78),Z5382,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6492 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u124 (R u116 Z2710 116) 124),Z3639⟩,⟨⟨(R u65 Z851 65),Z5560,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1946 u46 46),(R Z6870 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u116 Z2904 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3935 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z954 87),(R (R Z5668 u102 102) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2046,Z7009,Z2046,Z2046⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z249 u14 14),(R Z4617 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5846 u63 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2267 u60 60),(R Z7482 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3206⟩,⟨⟨Z543,(R (R Z5136 u86 86) u102 102),Z543,Z543⟩,⟨Z1422,Z6294,Z1422,Z1422⟩,⟨Z2500,(R Z7807 u64 64),Z2500,Z2500⟩,Z3471⟩,⟨⟨(R u78 Z704 78),(R Z5448 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6554 u30 30) u46 46),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u117 Z2744 117),Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4312 u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5701 u63 63) u102 102),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u121 Z2123 121),Z7071,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z351 4),Z4666,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),Z5986,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2334,Z7582,Z2334,Z2334⟩,(R u124 Z3301 124)⟩,⟨⟨(R u68 Z586 68),(R (R Z5171 u63 63) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z6358,Z1476,Z1476⟩,⟨(R Z2581 u52 52),(R (R Z7845 u46 46) u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3550⟩,⟨⟨(R u79 Z747 79),(R Z5493 u63 63),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1831 4),(R Z6657 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2762 53),Z3756⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4418 u63 63),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5773 u63 63) u106 106),Z1088,Z1088⟩,⟨Z2198,(R Z7187 u64 64),Z2198,Z2198⟩,(R u124 Z3085 124)⟩,⟨⟨(R u1 Z392 1),(R Z4705 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z6100 u64 64),Z1341,Z1341⟩,⟨Z2430,Z7675,Z2430,Z2430⟩,Z3353⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5330 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u87 Z1594 87),Z6458,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2665,Z3613⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5543 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u53 (R u39 Z1883 39) 53),Z6733,(R u53 (R u39 Z1883 39) 53),(R u53 (R u39 Z1883 39) 53)⟩,(R (R Z2881 u52 52) u64 64),Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4569 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1180 87),Z5809,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2233,(R Z7342 u64 64),Z2233,Z2233⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z466 u14 14),(R Z5094 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1384,(R Z6194 u30 30),Z1384,Z1384⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7754 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3417⟩,⟨⟨(R u78 Z688 78),(R Z5396 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1689 65),Z6502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),Z3647⟩,⟨⟨Z882,(R Z5565 u63 63),Z882,Z882⟩,⟨(R u39 Z1982 39),(R Z6882 u64 64),(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u57 Z2917 57),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4185 u63 63) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5676 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2076,(R Z7018 u46 46),Z2076,Z2076⟩,(R u121 Z2944 121)⟩,⟨⟨Z281,Z4629,Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5856 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2278 124),Z7506,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3247⟩,⟨⟨(R u4 Z554 4),(R (R Z5150 u86 86) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R Z6310 u30 30),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2504,Z7820,Z2504,Z2504⟩,Z3489⟩,⟨⟨(R u79 Z735 79),(R Z5466 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1789,(R (R Z6566 u30 30) u64 64),Z1789,Z1789⟩,(R u117 Z2750 117),Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4344,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z5753 u106 106),Z1023,Z1023⟩,⟨(R Z2131 u106 106),Z7109,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z365 68),(R Z4672 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1317,Z6006,Z1317,Z1317⟩,⟨Z2346,Z7637,Z2346,Z2346⟩,(R Z3314 u96 96)⟩,⟨⟨(R u68 Z592 68),(R (R Z5177 u63 63) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z6378,Z1498,Z1498⟩,(R u116 Z2599 116),Z3570⟩,⟨⟨(R u79 Z751 79),(R Z5498 u63 63),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1851 68),(R Z6670 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2784 117),Z3762⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4490 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1157 87),(R (R Z5785 u63 63) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2210,(R Z7237 u64 64),Z2210,Z2210⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R Z6129 u30 30),Z1349,Z1349⟩,⟨Z2439,(R Z7686 u64 64),Z2439,Z2439⟩,Z3372⟩,⟨⟨(R u79 Z637 79),(R Z5358 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1598 79),Z6470,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u124 (R u116 Z2697 116) 124),Z3617⟩,⟨⟨(R u78 Z797 78),(R Z5549 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1891 53),Z6787,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R Z2885 u52 52) u64 64),Z3808⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4584 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1197 32),(R Z5816 u63 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2237,(R (R Z7394 u46 46) u64 64),Z2237,Z2237⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5101 u63 63) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1390,(R Z6230 u64 64),Z1390,Z1390⟩,⟨Z2484,(R (R Z7762 u30 30) u64 64),Z2484,Z2484⟩,Z3424⟩,⟨⟨(R u78 Z692 78),Z5404,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1700 65),(R Z6530 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),Z3674⟩,⟨⟨Z899,(R Z5571 u63 63),Z899,Z899⟩,⟨(R u39 Z1995 39),(R Z6916 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u57 Z2926 57),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),(R Z5580 u63 63),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2030,(R Z6972 u30 30),Z2030,Z2030⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z207 65),Z4590,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1218 87),Z5828,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2242,(R Z7433 u64 64),Z2242,Z2242⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 Z525 79),(R Z5110 u86 86),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 Z1395 32),(R Z6253 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2492,(R Z7786 u64 64),Z2492,Z2492⟩,Z3441⟩,⟨⟨(R u78 Z697 78),(R Z5417 u63 63),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1729,(R Z6538 u30 30),Z1729,Z1729⟩,(R u117 Z2737 117),Z3683⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5685 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2081 u103 103),Z7028,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z335 4),(R Z4646 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R Z5865 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),(R (R Z7530 u30 30) u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3263⟩,⟨⟨(R u4 Z563 4),(R Z5158 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1458,Z6330,Z1458,Z1458⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7831 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨(R u79 Z740 79),(R Z5480 u63 63),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1815,(R Z6628 u64 64),Z1815,Z1815⟩,(R u53 Z2755 53),Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4376 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5762 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2159 u46 46),(R (R Z7136 u30 30) u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z373 68),(R Z4690 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z6054,Z1328,Z1328⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7646 u30 30),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3327⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5188 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z6409 u30 30),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2634 u52 52),Z3585⟩,⟨⟨(R u79 Z756 79),(R Z5524 u102 102),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z6688 u64 64),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2834 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4511 u63 63) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1164 87),(R Z5795 u63 63),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2220,Z7275,Z2220,Z2220⟩,(R u124 Z3094 124)⟩,⟨⟨Z436,(R Z4731 u63 63),Z436,Z436⟩,⟨Z1364,(R Z6154 u46 46),Z1364,Z1364⟩,⟨Z2454,(R Z7722 u64 64),Z2454,Z2454⟩,Z3382⟩,⟨⟨(R u78 Z679 78),(R Z5376 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1623 32),(R Z6489 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 (R u116 Z2706 116) 124),Z3633⟩,⟨⟨(R u65 Z840 65),Z5557,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6845 u30 30),Z1931,Z1931⟩,Z2901,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R (R Z5663 u102 102) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2042,(R Z6998 u30 30),Z2042,Z2042⟩,(R u121 Z2936 121)⟩,⟨⟨Z225,Z4608,Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5834 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z7460 u64 64),Z2253,Z2253⟩,Z3200⟩,⟨⟨(R u79 Z532 79),(R (R Z5131 u86 86) u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1405 32),Z6274,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2496,Z7797,Z2496,Z2496⟩,Z3447⟩,⟨⟨(R u78 Z701 78),(R Z5430 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6549 u30 30),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 Z2741 117),Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4309 u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5692 u63 63) u102 102),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u57 Z2089 57),(R Z7035 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u4 Z345 4),Z4656,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z5970,Z1288,Z1288⟩,⟨Z2321,(R Z7556 u64 64),Z2321,Z2321⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z577 68),(R Z5165 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R Z6348 u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7837 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩,⟨⟨(R u79 Z744 79),(R Z5487 u63 63),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1822 4),(R Z6652 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2759 53),Z3738⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4396,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z5767 u63 63) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z7162 u64 64),Z2194,Z2194⟩,(R u121 Z3040 121)⟩,⟨⟨Z384,Z4696,Z384,Z384⟩,⟨Z1337,Z6074,Z1337,Z1337⟩,⟨(R u39 Z2406 39),(R Z7666 u64 64),(R u39 Z2406 39),(R u39 Z2406 39)⟩,Z3341⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5321,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u87 Z1590 87),Z6450,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u116 Z2648 116),Z3594⟩,⟨⟨(R u32 Z778 32),(R Z5528 u102 102),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1871,(R Z6706 u64 64),Z1871,Z1871⟩,(R u117 (R u87 Z2847 87) 117),Z3786⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4558 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1177 87),Z5802,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2225,(R (R Z7289 u46 46) u64 64),Z2225,Z2225⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R Z461 u14 14),(R (R Z5087 u63 63) u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,Z6182,Z1375,Z1375⟩,⟨Z2472,(R (R Z7740 u30 30) u64 64),Z2472,Z2472⟩,Z3412⟩,⟨⟨(R u78 Z684 78),Z5384,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6493 u30 30),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u116 Z2715 116),Z3641⟩,⟨⟨Z859,Z5561,Z859,Z859⟩,⟨(R Z1948 u46 46),(R Z6873 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2905,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z961 87),(R (R Z5670 u102 102) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2047,Z7010,Z2047,Z2047⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z250 u14 14),(R Z4620 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),Z5848,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2268 u60 60),(R (R Z7485 u46 46) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3207⟩,⟨⟨Z546,(R (R (R Z5137 u63 63) u86 86) u102 102),Z546,Z546⟩,⟨Z1423,Z6302,Z1423,Z1423⟩,⟨Z2501,(R (R Z7814 u46 46) u64 64),Z2501,Z2501⟩,Z3472⟩,⟨⟨(R u79 Z732 79),(R Z5450 u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6557 u30 30),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u117 Z2745 117),Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4324 u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5703 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2125 121),Z7079,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z352 4),Z4668,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u30 30),(R Z5989 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2342,(R (R Z7596 u30 30) u64 64),Z2342,Z2342⟩,(R u124 Z3302 124)⟩,⟨⟨(R u68 Z587 68),(R Z5172 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z6361 u30 30),Z1495,Z1495⟩,⟨(R Z2582 u52 52),(R Z7847 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3563⟩,⟨⟨(R u79 Z748 79),Z5494,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1833 4),(R Z6658 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2763 53),Z3758⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4420 u63 63),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),(R (R Z5778 u63 63) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2202,Z7191,Z2202,Z2202⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u1 Z398 1),(R Z4706 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1344,Z6110,Z1344,Z1344⟩,⟨(R u79 Z2431 79),(R Z7677 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3355⟩,⟨⟨(R u78 Z631 78),Z5332,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u79 Z1595 79),Z6462,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u116 Z2693 116),Z3614⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5544 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6740,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,(R Z2882 u52 52),Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4574 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1181 87),(R Z5810 u63 63),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2234,(R (R Z7361 u30 30) u64 64),Z2234,Z2234⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z469,(R Z5095 u86 86),Z469,Z469⟩,⟨Z1387,Z6206,Z1387,Z1387⟩,⟨Z2481,(R (R Z7755 u30 30) u46 46),Z2481,Z2481⟩,Z3418⟩,⟨⟨(R u78 Z689 78),Z5399,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),Z6510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2725 53),Z3651⟩,⟨⟨Z885,Z5567,Z885,Z885⟩,⟨(R u39 Z1984 39),Z6898,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u57 Z2918 57),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4186 u63 63) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5678 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z7021 u64 64),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4634,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),Z5858,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2285 124),(R Z7508 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3258⟩,⟨⟨(R u4 Z555 4),(R (R Z5151 u86 86) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),Z6314,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2505,(R Z7822 u64 64),Z2505,Z2505⟩,Z3491⟩,⟨⟨(R u79 Z736 79),(R Z5467 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1793,(R (R Z6568 u30 30) u64 64),Z1793,Z1793⟩,(R u117 Z2751 117),Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4349,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5754 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2138,Z7112,Z2138,Z2138⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u68 Z366 68),Z4673,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,Z6010,Z1320,Z1320⟩,⟨Z2347,Z7640,Z2347,Z2347⟩,Z3317⟩,⟨⟨Z595,(R Z5179 u86 86),Z595,Z595⟩,⟨Z1499,Z6382,Z1499,Z1499⟩,(R u116 Z2601 116),Z3574⟩,⟨⟨(R u79 Z752 79),(R Z5502 u63 63),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1853 68),(R Z6672 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2807 53),Z3763⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4493 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1158 87),(R (R Z5788 u63 63) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2211,Z7242,Z2211,Z2211⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z422 65),(R Z4718 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z6130 u30 30),Z1358,Z1358⟩,⟨(R u79 Z2440 79),(R Z7691 u30 30),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3373⟩,⟨⟨(R u79 Z638 79),(R Z5359 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6474,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,(R u116 Z2699 116),Z3619⟩,⟨⟨(R u78 Z799 78),(R (R Z5550 u63 63) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1914 117),(R Z6792 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u116 Z2891 116),Z3823⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4585 u63 63) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),Z5819,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2238,(R Z7410 u64 64),Z2238,Z2238⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z493,(R (R Z5103 u86 86) u102 102),Z493,Z493⟩,⟨Z1391,(R Z6232 u64 64),Z1391,Z1391⟩,⟨Z2485,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2485,Z2485⟩,Z3425⟩,⟨⟨(R u78 Z693 78),(R Z5407 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z6532 u64 64),Z1706,Z1706⟩,(R u53 Z2731 53),Z3675⟩,⟨⟨(R Z911 u86 86),Z5572,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u39 Z1998 39),(R Z6931 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u57 Z2927 57),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27260 ok27260)
