import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 9372026952319524274228) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 124804502618132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312604388730732592) (lf 7231817313704694988822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812062219) (lf 112159246368844) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337364) (lf 8265105217603160948794) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 846777893270290488) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986815033) (lf 882790195534528538) (lf 7986815033) (lf 7986815033))) (node (node (lf 46732801155093) (lf 138554572316784) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104749883086422042) (lf 1144052857508446284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401323032608) (lf 87970325725196) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260709) (lf 114360215797796) (lf 3260709) (lf 3260709))) (node (node (lf 103364831690900) (lf 139654889193518) (lf 103364831690900) (lf 103364831690900)) (node (lf 963880284776317062) (lf 1135033564565127258) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461608) (lf 999900281875922958) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473751) (lf 999917877149237308) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335435) (lf 126452763508782) (lf 1335435) (lf 1335435)) (node (lf 3288637453) (lf 1080963973643927606) (lf 3288637453) (lf 3288637453)) (node (lf 132505178579089) (lf 1022418280818081818) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 87970996813846) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 9060384846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 8486529196882861523002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1044959920737026108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1139548161054703804) (lf 91270202834976) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 963853893275631750) (lf 1026920777309929518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100906021045) (lf 138553766740046) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859779) (lf 9395994636) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 846773493143404592) (lf 3424565) (lf 3424565))) (node (node (lf 123156108083344) (lf 8486340042399976734772) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 1135039062928654438) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 999917874062229518) (lf 1958125) (lf 1958125)) (node (lf 3342685) (lf 8560181070686570725444) (lf 3342685) (lf 3342685)))) (node (node (node (lf 188423) (lf 98965106884660) (lf 188423) (lf 188423)) (node (lf 401425) (lf 8855464076158700388406) (lf 401425) (lf 401425)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 122058542596118) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 131950321729620) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 963882476215369804) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 15235334214) (lf 122610245066907) (lf 122610245066907)) (node (lf 9408965512754617893054) (lf 104464342810656) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416393367) (lf 1008918473160097838) (lf 12416393367) (lf 12416393367)) (node (lf 175925887369248) (lf 1080987063388209236) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003074083391570215076) (lf 999881590177972238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 14899609648) (lf 3408193) (lf 3408193))) (node (node (lf 125906229469349) (lf 1008905279020580916) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521035) (lf 1022435872064864268) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 6936696429023057936404) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 122059750080592) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384583) (lf 1080963975053443126) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 9371864826031473524794) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 124805710577702) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 6789122479731647971354) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 138553095938138) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 8855419052257054507084) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 6493893502061884063756) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 118757993938976) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 1026940568519524398) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1135030265761759318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 7674566188674247294990) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408207) (lf 999913478834225208) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981061849222) (lf 1135024765921837108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 124804099964942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 101165002326036) (lf 8523735143) (lf 8523735143)) (lf 3539313)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 8855274924974350483510) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1022405086409916438) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 999883789738131478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476770955) (lf 963882479503720524) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995749) (lf 1135024766324490298) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 1022435875017654328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862694456) (lf 936833391063072794) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12147925139) (lf 819754091852234798) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 126450682986574) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 792710506405560332) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 7969822193439333613606) (lf 3391789) (lf 3391789))) (node (node (lf 2214813719) (lf 8043600170231632674868) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 8486529217773582450784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992018976014504) (lf 999902480899211278) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211609) (lf 127555966140476) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597603) (lf 16912539694) (lf 1597603) (lf 1597603)) (node (lf 11068532865974057385996) (lf 8412679167994082541622) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1008921229187940496) (lf 1044959918455324698) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 855780696290361366) (lf 811059) (lf 811059))) (node (node (lf 79174434898054) (lf 16912523342) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 8855473085556978401338) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905540248) (lf 124808529952848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 7969786161343779700768) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 102259816349742) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866551) (lf 139654889193550) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 5682263785514463297550) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 12752126000) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 918833285265195060) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 1044957168870948878) (lf 1941675) (lf 1941675)) (node (lf 3440993) (lf 118760409858116) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 1008905281503756340) (lf 1237127) (lf 1237127)) (node (lf 16107577512) (lf 1135033562149208118) (lf 16107577512) (lf 16107577512)) (node (lf 981902380672499858) (lf 1022420480512458788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958565) (lf 107762206408726) (lf 958565) (lf 958565))) (node (node (lf 10805715087) (lf 1008923973201428566) (lf 10805715087) (lf 10805715087)) (node (lf 135801968320663) (lf 1080976068271833164) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 15235416144) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3482023) (lf 7969876233336327274528) (lf 3482023) (lf 3482023))) (node (node (lf 14563877013) (lf 123151745400878) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 1080989262411497556) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 855768601125404686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7969840217733447778360) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682161262724) (lf 138550545334324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 15234859020) (lf 14698504387) (lf 14698504387)) (node (lf 893005) (lf 999887088138846228) (lf 893005) (lf 893005)) (node (lf 3260777) (lf 122060286951512) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1384581) (lf 102263507501114) (lf 1384581) (lf 1384581)) (node (lf 12282388643) (lf 1035930175722340410) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 1022420481317765168) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 7674566195271317061658) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422773267) (lf 138553498574944) (lf 3422773267) (lf 3422773267)) (node (lf 101717107974313) (lf 8486511192379956658252) (lf 101717107974313) (lf 101717107974313)) (node (lf 123160269373654) (lf 7231790286609372577804) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227925) (lf 14899478560) (lf 3227925) (lf 3227925))) (node (node (lf 10805797013) (lf 1026943867054456878) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 9371972927815693402198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161893) (lf 87970459942926) (lf 7584161893) (lf 7584161893)) (node (lf 3211601) (lf 1044936275599786040) (lf 3211601) (lf 3211601))) (node (node (lf 3825541159) (lf 8486484157588052852788) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 16845488142) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 103364025614356) (lf 8523735087) (lf 8523735087)) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 483371) (lf 8265060179407863906358) (lf 483371) (lf 483371)) (node (lf 62127843418129) (lf 1022425977131155478) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 6789122477532624715798) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624270987) (lf 1080976069815566412) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 12348842040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 122056126201882) (lf 1040507) (lf 1040507))) (node (node (lf 5838675991) (lf 98961684070446) (lf 5838675991) (lf 5838675991)) (node (lf 9224218816401005428890) (lf 138552827101262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958062240) (lf 828739303424589836) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359023) (lf 114360350015526) (lf 3359023) (lf 3359023))) (node (node (lf 157232310468630) (lf 1135007173735530548) (lf 157232310468630) (lf 157232310468630)) (node (lf 5973286983) (lf 8855473106447699329120) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 12751847438) (lf 892971) (lf 892971)) (node (lf 3359067) (lf 13289111622) (lf 3359067) (lf 3359067)))) (node (node (node (lf 303109) (lf 837768495663366196) (lf 303109) (lf 303109)) (node (lf 91277957880799342247591950) (lf 8412697182392592056374) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8855446076609772716176) (lf 1022418281220735008) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 855785094336938006) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 117656670355540) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9372026955618059157562) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866572952) (lf 1022425980218163268) (lf 123159866572952) (lf 123159866572952)) (node (lf 210015244730478) (lf 855785095008026656) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 2214797333) (lf 1008908577555300398) (lf 2214797333) (lf 2214797333)) (node (lf 17047216310) (lf 138552827101268) (lf 17047216310) (lf 17047216310)) (node (lf 130307766132901) (lf 81373390077966) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359035) (lf 107763951239216) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 8265060178308352278580) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 1022407284762116108) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 5903633724897170210836) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 114362497499206) (lf 3375461) (lf 3375461)))) (node (node (node (lf 335879) (lf 138550545784884) (lf 335879) (lf 335879)) (node (lf 131953274978448) (lf 918836584202731578) (lf 131953274978448) (lf 131953274978448)) (node (lf 51133264076869) (lf 124805576359972) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564533) (lf 999917874599100438) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 8265105227498765598796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555817045) (lf 14496325720) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178761) (lf 7969885240535582031904) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 123151745450030) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 138553900974164) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 693632414114856974) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 104465953423416) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 1008905279020630068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1022405085873045518) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 855780696156143636) (lf 16980484325) (lf 16980484325)) (node (lf 3539307) (lf 127557845188696) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646737) (lf 1008908580038639674) (lf 1646737) (lf 1646737)) (node (lf 6863008549520194945170) (lf 981886979388637242) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 1022435874480783408) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 87971265249306) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1080989263820882020) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 8486529206778466173004) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139652943790294) (lf 999881590043754508) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211543) (lf 96768029491236) (lf 3211543) (lf 3211543))) (node (node (lf 12684845205) (lf 1035953265466703918) (lf 12684845205) (lf 12684845205)) (node (lf 1026932878649892996) (lf 1144052858179534934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584161833) (lf 91268994875406) (lf 7584161833) (lf 7584161833)) (node (lf 3375445) (lf 122058542907452) (lf 3375445) (lf 3375445))) (node (node (lf 7046766629) (lf 8412724202890844700724) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697860) (lf 1022407285298987028) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 114359142055956) (lf 17114718439) (lf 17114718439)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 8926167086) (lf 1204359) (lf 1204359)) (node (lf 102266058326154) (lf 1026920777310126134) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085556937) (lf 1044959918186889238) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 7305631311597431685142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1155085) (lf 1144026463994478597) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 8486511182484352008250) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 1022425979681292348) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 6789140497428692369440) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834835) (lf 138550545121326) (lf 100615582834835) (lf 100615582834835)) (node (lf 499771) (lf 1026943867054456910) (lf 499771) (lf 499771)) (node (lf 827491) (lf 7969876222341210996748) (lf 827491) (lf 827491)) (node (lf 3506479) (lf 7969822198936891752496) (lf 3506479) (lf 3506479))) (node (node (lf 1318945) (lf 837768492375031860) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1135033565236215908) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 108861181181966) (lf 811083) (lf 811083)) (node (lf 3490139) (lf 14899724380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1351813) (lf 98961281417223) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 8855446061760190873654) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 855787293360226326) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 123154362794068) (lf 5435957263) (lf 5435957263)) (node (lf 135802505339063) (lf 1008918473160114252) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191309338) (lf 1022435875957178438) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1148555360443678942) (lf 855787294031314976) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972959257) (lf 138550947823662) (lf 5972959257) (lf 5972959257)) (node (lf 3825606689) (lf 1080983764853276756) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 7231799294908138962958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506491) (lf 114361021104176) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 1135019268363616308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 1022420478901846028) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 5903651739295679725588) (lf 1663147) (lf 1663147)) (node (lf 3506533) (lf 14899789894) (lf 3506533) (lf 3506533)))) (node (node (node (lf 598057) (lf 837769595174993974) (lf 598057) (lf 598057)) (node (lf 3959873587) (lf 8412634134196832010298) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1022418281623388198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 1044957169407819798) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027202705) (lf 1008926172224684122) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 1135024767532449868) (lf 3825655861) (lf 3825655861)) (node (lf 12839366271999406669900) (lf 127558583386204) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3293449) (lf 114359947362336) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 1008923970718318638) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8412697199984778100822) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6789122473134578204686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 882806688208945208) (lf 3375437) (lf 3375437))) (node (node (lf 819747502366670982) (lf 138550545383476) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 1022420479036063758) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 7231952420594004721684) (lf 7584211047) (lf 7584211047)) (lf 3441009))) (node (node (node (lf 7379454317793767374980) (lf 1080966174076698682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286613) (lf 1080966172667183162) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 15235153968) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 103364428267546) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 1144039658604183652) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 8855473095452583051340) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555735073) (lf 7231844329804901122060) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408159) (lf 103365099356196) (lf 3408159) (lf 3408159))) (node (node (lf 12684894349) (lf 1080990361923141678) (lf 12684894349) (lf 12684894349)) (node (lf 98530627489893313900199942) (lf 9371954915616207143002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 96766553096206) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490133) (lf 999907981544439868) (lf 3490133) (lf 3490133))) (node (node (lf 11342766245) (lf 8855464075059188760628) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 1022420479438716948) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992464) (lf 127553281785876) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1144052855897833524) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758518798) (lf 1044959918052671508) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192074449) (lf 7305604289999667413014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5033385995) (lf 112155823800327) (lf 5033385995) (lf 5033385995)) (node (lf 93091568025196665124454420) (lf 8412679170193105797178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 104465953480760) (lf 135804653068439) (lf 135804653068439)) (node (lf 7047159865) (lf 107762474844186) (lf 7047159865) (lf 7047159865))) (node (node (lf 10182836929063844724740) (lf 138554572333168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 117653516222542) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 90169349013516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309861) (lf 118758262374436) (lf 3309861) (lf 3309861))) (node (node (lf 103364831690892) (lf 819754093462863924) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035937878814244998) (lf 1135039062123348058) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855486620552901755048) (lf 101164599672846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490135) (lf 118759872987196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 131950321729582) (lf 1597579) (lf 1597579)) (node (lf 4094042125) (lf 138550679601206) (lf 4094042125) (lf 4094042125)) (node (lf 132506252353737) (lf 1022431474957811738) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 6789140491931134230550) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 123154228576334) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8855464078357723643962) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 12617277500) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105000128700) (lf 6789194540624220913696) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 963870386017198214) (lf 1080963973643681838) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091067) (lf 1144039658134208590) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 14899314700) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 103365904662576) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 8855274923874838855732) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1144052859253276774) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 118756785979406) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 319495) (lf 319495)) (node (lf 925745) (lf 1135032462637563958) (lf 925745) (lf 925745)) (node (lf 14430134419) (lf 15235022880) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 12751912982) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 131950455947348) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1008918473160163404) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1022435876628267088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 122058542678048) (lf 3293443) (lf 3293443))) (node (node (lf 14563877015) (lf 1080976068271767598) (lf 14563877015) (lf 14563877015)) (node (lf 175925618933792) (lf 138553498271828) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892455) (lf 82472901722126) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 127555160834096) (lf 3440961) (lf 3440961))) (node (node (lf 810740302977712260) (lf 1026919677798498356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980291) (lf 124803965747212) (lf 13758980291) (lf 13758980291)) (node (lf 925805) (lf 7231844334202947633172) (lf 925805) (lf 925805)) (node (lf 3457383) (lf 13959397456) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646727) (lf 1080963975187660854) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 102260219166778) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1044959919260631078) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 855771900465643546) (lf 974935) (lf 974935))) (node (node (lf 3422724115) (lf 1026943869403299936) (lf 3422724115) (lf 3422724115)) (node (lf 466997) (lf 1135026966555738188) (lf 466997) (lf 466997)) (node (lf 140202833862871) (lf 639588119074684940) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 122056528855072) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 1080983764853276718) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 9371954913417183887446) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274597) (lf 7969714093854136991758) (lf 7047274597) (lf 7047274597)) (node (lf 3440975) (lf 114361557975096) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 9371909858729212428340) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 124809469083662) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 7231970434992514236436) (lf 7449927759) (lf 7449927759)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1135009372893036598) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 1022407285433204758) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856689) (lf 84672461881366) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624254603) (lf 1008918475643289676) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995733) (lf 8265123232001670463546) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 972878682836893752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872483031964266987576) (lf 114359544709146) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 12147957909) (lf 837768490630152238) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 131948912214094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 96766418878476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 101166210285606) (lf 3440941) (lf 3440941))) (node (node (lf 2214813711) (lf 8264961099116549947444) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 8855464099248444571744) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 103363622961166) (lf 909421) (lf 909421)) (node (lf 3227993) (lf 122058945577028) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 139646903238702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973654683660) (lf 8486466144289054965814) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1080978823225868432) (lf 1022407286104293408) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 999895884366217238) (lf 679987) (lf 679987))) (node (node (lf 79174434898054) (lf 16912072711) (lf 79174434898054) (lf 79174434898054)) (node (lf 11437512781245968695334) (lf 1135033562417643578) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123159866687640) (lf 15235530942) (lf 123159866687640) (lf 123159866687640)) (node (lf 1720444884832141422) (lf 999895885037305888) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797335) (lf 102260219002926) (lf 2214797335) (lf 2214797335)) (node (lf 12819316918) (lf 1026938369496236116) (lf 12819316918) (lf 12819316918)) (node (lf 107598678076773038304280612) (lf 5903624714399380570126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 918833285667848244) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 14899331086) (lf 1958115) (lf 1958115)) (node (lf 3473761) (lf 13154091076) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 1368199) (lf 1368199)) (node (lf 131953274978448) (lf 1135039059707428918) (lf 131953274978448) (lf 131953274978448)) (node (lf 51133264076883) (lf 1022425978070679588) (lf 51133264076883) (lf 51133264076883)) (node (lf 958549) (lf 108861718052886) (lf 958549) (lf 958549))) (node (node (lf 11879456911) (lf 1008923973335646294) (lf 11879456911) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 138552155996236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 124809066020952) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 882793494069411872) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 16912072750) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 138553766740052) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 7231817309306648477710) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 846777891189915704) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682362613892) (lf 1144013269854961716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 1022398488803180558) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 87970862596116) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 1044953867785830488) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646725) (lf 102263641718842) (lf 1646725) (lf 1646725)) (node (lf 12282388627) (lf 1080966172667134010) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1022424879364341808) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7969714100451206758426) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 138553498271751) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 8855446073854818779212) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144037465621479638) (lf 81373255860236) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 127554087092256) (lf 3277077) (lf 3277077))) (node (node (lf 10805797005) (lf 1080987063388209198) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 1135033564296691798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 6936714440123032567822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244369) (lf 12348784696) (lf 3244369) (lf 3244369))) (node (node (lf 7046766631) (lf 8855419039062914973748) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1022399588717477908) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 12751896596) (lf 7449731119) (lf 7449731119)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 98964972404782) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 8412634131997808754742) (lf 3959808043) (lf 3959808043)) (node (lf 101553310987325458780586000) (lf 1022431474689376278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587504) (lf 6936696430122569564182) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476885643) (lf 138552155930629) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025317) (lf 1135026965347778618) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 15235219512) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 10335518746) (lf 1007707) (lf 1007707))) (node (node (lf 5838659603) (lf 981883680853491758) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1144031961552699470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709957996704) (lf 101164465455116) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408175) (lf 11140825126) (lf 3408175) (lf 3408175))) (node (node (lf 157232310468622) (lf 9371765743541136310324) (lf 157232310468622) (lf 157232310468622)) (node (lf 7047028807) (lf 1135033564967780448) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 882783598464761870) (lf 909411) (lf 909411)) (node (lf 3391835) (lf 13960200272) (lf 3391835) (lf 3391835)))) (node (node (node (lf 565253) (lf 837768495797583924) (lf 565253) (lf 565253)) (node (lf 11142328842871013457934) (lf 8855419040162426601526) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728595) (lf 1022420480244023328) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 828744800982728726) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 117656804573268) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 1144052856300486714) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 124807723843652) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 7969822190140798730272) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410069) (lf 1026922976333217838) (lf 3825410069) (lf 3825410069)) (node (lf 4094107697) (lf 1144031961552699476) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644037) (lf 6493929531958414721038) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391803) (lf 108863462883376) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 8412634130898297126964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 6789077440436839301140) (lf 1859755) (lf 1859755)) (node (lf 3391845) (lf 118760544075846) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204817) (lf 138550545801268) (lf 204817) (lf 204817)) (node (lf 1466419) (lf 7896125300132025040954) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 1044959919126413348) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852433461) (lf 118757322850326) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 1080981567373705302) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 8412679180088710447180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 15235481688) (lf 53332555817037) (lf 53332555817037)) (node (lf 3211529) (lf 108862389141536) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 131948912214062) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 138554572144724) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 999883789201260558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 12752191544) (lf 3162439) (lf 3162439))) (node (node (lf 100616656707747) (lf 1026919677798547508) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 1022407284896333838) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7231916391796985692180) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 1818716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384601) (lf 1008908580172857402) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 1008908577555513402) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 124806381666352) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 96767358402586) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 1080989263955099748) (lf 10403111059) (lf 10403111059)) (node (lf 101717040758936) (lf 8855464088253328293964) (lf 101717040758936) (lf 101717040758936)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7674674287159932289060) (lf 3227927) (lf 3227927))) (node (node (lf 12684845197) (lf 1080989262411497518) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 855780695753490446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391829) (lf 12752224316) (lf 3391829) (lf 3391829))) (node (node (lf 3825606697) (lf 8855446060660679245876) (lf 3825606697) (lf 3825606697)) (node (lf 936861435992506508) (lf 1022408384810631188) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 118757188632596) (lf 1974385) (lf 1974385)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 119855693643822) (lf 1335431) (lf 1335431)) (node (lf 3288686629) (lf 1080963973643878454) (lf 3288686629) (lf 3288686629)) (node (lf 132505178579145) (lf 1022405086678351898) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 7674566193072293806102) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9887797105876965343236) (lf 1144026464464650316) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936804533563976614036) (lf 8855446063959214129210) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1022435875286089788) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 6936714450018637217824) (lf 2056411) (lf 2056411))) (node (node (lf 118209782161559) (lf 1144013269854748718) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 138553498271822) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 107761535320076) (lf 843875) (lf 843875)) (node (lf 3522863) (lf 101166881374256) (lf 3522863) (lf 3522863))) (node (node (lf 794657) (lf 8043618184630142189620) (lf 794657) (lf 794657)) (node (lf 5973352521) (lf 1135039062794436708) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 936826793993306126) (lf 811051) (lf 811051)) (node (lf 3539291) (lf 1556572) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1613957) (lf 98965106835508) (lf 1613957) (lf 1613957)) (node (lf 401455) (lf 1135030263614275638) (lf 401455) (lf 401455)) (node (lf 5839151123) (lf 1022435873407041568) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 999902481436082198) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 125351037140999) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1035940071326990412) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 124807858061382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443678910) (lf 7969840204539308245024) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5973155865) (lf 1144016568389681198) (lf 5973155865) (lf 5973155865)) (node (lf 1441184869865881632) (lf 138553095569492) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9003074085041039229092) (lf 7305586271203111387150) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 999917876343930928) (lf 3522875) (lf 3522875))) (node (node (lf 99517145063587) (lf 9371864822732938641460) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107537483) (lf 1022424876948422668) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 84672327663636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539301) (lf 127556637229126) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605869320014184452) (lf 100064618512438) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 8486421110491804434490) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 1022425978204897318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138554908639412) (lf 14899396630) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7674638256168252850316) (lf 1035947770123173978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9371909871923351961676) (lf 3825655861) (lf 3825655861)) (node (lf 1567305453124927564) (lf 1859676) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3326217) (lf 972865486616985632) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 1080981565829988398) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1135026967226826838) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 855771899660337166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 107764488110136) (lf 3457357) (lf 3457357))) (node (node (lf 1035920284480454790) (lf 1144013269855010868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132727140365) (lf 1022425976594284558) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 7674674278363839266836) (lf 8523751535) (lf 8523751535)) (lf 3457393))) (node (node (node (lf 1138699) (lf 138550948438074) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 138550948036666) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 16845766704) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 972881983452151834) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1080990363332509798) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281242) (lf 1135033563625603148) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287299617) (lf 7674566187574735667212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490079) (lf 12752027684) (lf 3490079) (lf 3490079))) (node (node (lf 12684796045) (lf 138553900974126) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 8855464095949909688410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 6936804512115580141582) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359063) (lf 108864268189756) (lf 3359063) (lf 3359063))) (node (node (lf 11879653543) (lf 1135032462503346228) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027648652) (lf 1022425976996937748) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992432) (lf 6493947550754970746902) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506553))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 8264979114614571089974) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 15234924564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074417) (lf 7674539171474529533974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 963882476215304197) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 8486466146488078221370) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1022431476971077688) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825560) (lf 999907979262738458) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10182981044251920580612) (lf 139654889250942) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 123151745450062) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 7231916387398939181068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863))) (node (node (lf 103364428988556) (lf 819754093865517108) (lf 103364428988556) (lf 103364428988556)) (node (lf 8486466154191170060422) (lf 9372026973210245202010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 855787292823355406) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539287) (lf 12617220156) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335443) (lf 131950455947310) (lf 1335443) (lf 1335443)) (node (lf 4093943821) (lf 1144014369366638646) (lf 4093943821) (lf 4093943821)) (node (lf 132506252353681) (lf 1022435873004388378) (lf 132506252353681) (lf 132506252353681)) (node (lf 974899) (lf 6936714444521079078934) (lf 974899) (lf 974899))) (node (node (lf 3154255887) (lf 126452897726542) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424645268) (lf 1135032462905999418) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 15235252284) (lf 123709622509721) (lf 123709622509721)) (node (lf 139105000063164) (lf 855780696961450016) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 963870385950048390) (lf 138550679355438) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 138553900974158) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 972881984928546864) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 1135009372758818868) (lf 3422871587) (lf 3422871587)) (node (lf 14564270279) (lf 1144052859924365424) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 122055320895502) (lf 2056429) (lf 2056429)) (node (lf 3375457) (lf 114362363281476) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 981883683739484212) (lf 581639) (lf 581639)) (node (lf 7583703081) (lf 9371972910223507357750) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 1022408385884373028) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 882787996511272982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 16912523348) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1026932871938080844) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 124808529150032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 12751994912) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 138552155930670) (lf 10805780629) (lf 10805780629)) (node (lf 1441184869865881632) (lf 1144037459110920276) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731273252903) (lf 6493947546356924235790) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 855787295641927736) (lf 3473729) (lf 3473729))) (node (node (lf 1026913085091496068) (lf 1035926877187457076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698520779) (lf 124809469067276) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 7969714097152671875092) (lf 7315693645) (lf 7315693645)) (node (lf 3506535) (lf 14899871824) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1187973) (lf 138550680002614) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 1008908577555464250) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 15235072038) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974903) (lf 7231844337501482516506) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 466985) (lf 9371927886321861476428) (lf 466985) (lf 466985)) (node (lf 140202699612375) (lf 999877191997177868) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 10738171936) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868939) (lf 138553095569454) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907840311491) (lf 8486529212276024311894) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 720654011879129102) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457359) (lf 972878680756518968) (lf 3457359) (lf 3457359))) (node (node (lf 2751782949) (lf 8265123228703135580212) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 7674692292762348781588) (lf 7449927727) (lf 7449927727)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 918834385179476022) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1022413882503069718) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 6051252714582900473878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403045515) (lf 1008918475777507404) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447573) (lf 8412697184591615311930) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 101161714286648) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 999917874867535898) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 810731505810817156) (lf 918833285130780718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 16912121934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958062288) (lf 7231952416195958210572) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457325) (lf 103365233573926) (lf 3457325) (lf 3457325))) (node (node (lf 2214780943) (lf 8412535051706494795828) (lf 2214780943) (lf 2214780943)) (node (lf 4899528773) (lf 1135032465456136288) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 972881982646845454) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 13154893892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 139647037456430) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 8855401025763917086774) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653840) (lf 1022408385615937568) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111830139851395718072385586) (lf 96767089967126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9664848006) (lf 16912539726) (lf 9664848006) (lf 9664848006)) (node (lf 11437512781245968695318) (lf 9371981919621785370682) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311374549144) (lf 1556579) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 96767761055776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 963872580610506798) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044470) (lf 1035945568885194836) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 6936642382528994508814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 7969876242132420296752) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 7896125296833490157620) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1022401787203895308) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 127552879132686) (lf 1958091) (lf 1958091)) (node (lf 3490145) (lf 14899773508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 1026919680013271092) (lf 1630343) (lf 1630343)) (node (lf 16107577488) (lf 9372026953419035902006) (lf 16107577488) (lf 16107577488)) (node (lf 48933972369477) (lf 1022431475628900388) (lf 48933972369477) (lf 48933972369477)) (node (lf 958517) (lf 936831192039817238) (lf 958517) (lf 958517))) (node (node (lf 14026940559) (lf 1026938369496236039) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1144026463994544204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 124809469689944) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 999906880153747488) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 117653516222510) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 1144039658134208596) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7305604285601620901902) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 999902483717783608) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 963869282075836468) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1022399588314824718) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980517101) (lf 6789140490831622602772) (lf 16980517101) (lf 16980517101)) (node (lf 3391851) (lf 14496268376) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253521) (lf 102263507550266) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 138550947987514) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1022425978875985968) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 720660608948895770) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 138553498591328) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857256) (lf 1135030265090670668) (lf 101717040857256) (lf 101717040857256)) (node (lf 139653010940122) (lf 5903633720499123699724) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326229) (lf 6936768495413189017636) (lf 3326229) (lf 3326229))) (node (node (lf 12684894363) (lf 138553498271790) (lf 12684894363) (lf 12684894363)) (node (lf 1026930679425286276) (lf 1135039061854912598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258185) (lf 90169483231246) (lf 7047258185) (lf 7047258185)) (node (lf 3260753) (lf 14899675192) (lf 3260753) (lf 3260753))) (node (node (lf 3288670245) (lf 1135026964945125428) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1022401787740766228) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343)) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 102263507337262) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 8855355989767643299894) (lf 12550758563) (lf 12550758563)) (node (lf 101553901283135817486237712) (lf 124804636835862) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 855771900197208086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624369291) (lf 138552156397644) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 9371927876426256826426) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 12349038648) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 14899429402) (lf 1007675) (lf 1007675))) (node (node (lf 5838921751) (lf 1008905279020367918) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1026940568519524430) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 103363488743436) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440943) (lf 6936804530807277813808) (lf 3440943) (lf 3440943))) (node (node (lf 157232310435854) (lf 7527109350565335220276) (lf 157232310435854) (lf 157232310435854)) (node (lf 5436416069) (lf 1135039062526001248) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 999906878945787918) (lf 909387) (lf 909387)) (node (lf 3440987) (lf 122060287754328) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155205) (lf 918833288956182580) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013425166) (lf 1135026965079343158) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5839167571) (lf 1022424878290599968) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 999900282412793878) (lf 2007251) (lf 2007251))) (node (node (lf 2214731791) (lf 119855827861588) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091751) (lf 112155823816780) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388745191374922) (lf 15235317828) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 140204310257855) (lf 999900283083882528) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972893717) (lf 1035930175722176558) (lf 5972893717) (lf 5972893717)) (node (lf 4094107681) (lf 1008926169741606996) (lf 4094107681) (lf 4094107681)) (node (lf 134705812644005) (lf 6789077437138304417806) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440955) (lf 7969930285327948841008) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 1022413881831981068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056395) (lf 6936651393026784149524) (lf 2056395) (lf 2056395)) (node (lf 3424613) (lf 122059078991942) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335889) (lf 1144013270325116980) (lf 335889) (lf 335889)) (node (lf 3691421747) (lf 8043699252721969889338) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 15235055652) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 122055857766422) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 138552827101189) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 8486466156383682871372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 14496522328) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227913) (lf 936836689597956128) (lf 3227913) (lf 3227913))) (node (node (lf 3959644171) (lf 16912121902) (lf 3959644171) (lf 3959644171)) (node (lf 14161633475) (lf 1144046255204073556) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 84671925010446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 7674728341350577111096) (lf 3293511) (lf 3293511))) (node (node (lf 127005875314855) (lf 1035926877187506228) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688525) (lf 1022413881966198798) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484301) (lf 96766955749396) (lf 16980484301) (lf 16980484301)) (node (lf 3375473) (lf 15570108508) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646745) (lf 1026922978548154426) (lf 1646745) (lf 1646745)) (node (lf 31339638579237) (lf 1026922976333430842) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1044959919931719728) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 828747000005984282) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 138553767010404) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 1135032464113958988) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555800657) (lf 693631314603229196) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326231) (lf 101166076067876) (lf 3326231) (lf 3326231))) (node (node (lf 10805747853) (lf 138553766740014) (lf 10805747853) (lf 10805747853)) (node (lf 47834057990211) (lf 8855446081551400173658) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404901) (lf 7674638246268285353998) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424597) (lf 882808887232200764) (lf 3424597) (lf 3424597))) (node (node (lf 7046832169) (lf 1135030263480057908) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1022413882368851988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 9932865556) (lf 62129856913489) (lf 62129856913489)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 123154228576302) (lf 1597575) (lf 1597575)) (node (lf 2885984269) (lf 138550679552054) (lf 2885984269) (lf 2885984269)) (node (lf 132506252353741) (lf 1022407285701640218) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 720658409925640214) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 1144026463994478599) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759972) (lf 1135030263882711098) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 124807186972732) (lf 5973401625) (lf 5973401625)) (node (lf 2056379) (lf 855774099891585056) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 837769590141796398) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 1144037459110920270) (lf 499765) (lf 499765)) (node (lf 1876195) (lf 114358605185036) (lf 1876195) (lf 1876195)) (node (lf 3309875) (lf 855787295105056816) (lf 3309875) (lf 3309875))) (node (node (lf 15100813465) (lf 8264979113515059462196) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 9372026978707803340900) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 114358739402766) (lf 614443) (lf 614443)) (node (lf 3195229) (lf 1818814) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1105927) (lf 98964972666932) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 9371954895824997842998) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 124805307924512) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 103364159832086) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 125353386082388) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1080976068271784012) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388194831515674) (lf 124809469542470) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555360443547838) (lf 103364830920736) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268893333) (lf 112155823800366) (lf 10268893333) (lf 10268893333)) (node (lf 175925887434800) (lf 1026943867054456916) (lf 175925887434800) (lf 175925887434800)) (node (lf 8707908163813707907236) (lf 7674521152677973508110) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 118759067680816) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130211) (lf 98961684283444) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107553867) (lf 1022425976460066828) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 6051252713483388846100) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 999917878491414608) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1187975) (lf 963870384875814966) (lf 1187975) (lf 1187975)) (node (lf 92484965266054652776169490) (lf 8855355991966666555450) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974708232082422267924) (lf 1022431475763118118) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 127553416003606) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 138553095569413) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 8265123241897275113548) (lf 466999) (lf 466999)) (node (lf 1567305453124878412) (lf 127558584352872) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3195149) (lf 999917875270189088) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 138552827101230) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 8412724221582542372950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7231844330904412749838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 108863999754296) (lf 3490125) (lf 3490125))) (node (node (lf 8486322021408760414342) (lf 8043744285419708792884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458639373) (lf 1022431474152505358) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 7969822183543728963604) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 138550948454458) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 1144016568389894202) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 846777891659677752) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 122058542628890) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446215706) (lf 1135039061183823948) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585320401323098192) (lf 720652912367501324) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522847) (lf 7969876235535350530084) (lf 3522847) (lf 3522847))) (node (node (lf 846764701211852940) (lf 138554572144686) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 127008023060679) (lf 1135032465053483098) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 855785093800067086) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408215) (lf 936852082760745020) (lf 3408215) (lf 3408215))) (node (node (lf 12416524455) (lf 9371972909123995729972) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 6789095455934860443670) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539321))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 8412553067204515938358) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1022401787874983958) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 693636812161368086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403029131) (lf 963882479369502796) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740181) (lf 8855401027962940342330) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 972878681226281016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862825528) (lf 108861986488346) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10182981059645284720644) (lf 139654889267326) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015911211163) (lf 125351037141070) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 7674638245168773726220) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 96768163708966) (lf 3375405) (lf 3375405))) (node (node (lf 103364831641740) (lf 7896026217641687826484) (lf 103364831641740) (lf 103364831641740)) (node (lf 1035945575462789254) (lf 1144052858447970394) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110232232) (lf 7231970431693979353102) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178841) (lf 14899707964) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 16912523310) (lf 1597587) (lf 1597587)) (node (lf 11068532865974057386020) (lf 8265105215404137693238) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1080987069898653896) (lf 124804905271322) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811091) (lf 91269531746326) (lf 811091) (lf 811091))) (node (node (lf 5301985295) (lf 131950455947342) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 9371972912422530613306) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 16845865020) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703804) (lf 7674638256163890004000) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253401) (lf 918836583665713198) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 138554572144718) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 5534689832924518449166) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 104465416552496) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 9371783757939645825076) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1022395190134030348) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 9530212366) (lf 1941707) (lf 1941707)) (node (lf 3408225) (lf 999917877686108228) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1171591) (lf 981883683873701940) (lf 1171591) (lf 1171591)) (node (lf 11879645328) (lf 8855473083357955145782) (lf 11879645328) (lf 11879645328)) (node (lf 14698569875) (lf 1022418281489170468) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 999906879482658838) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 16912539732) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322647) (lf 1035940071327039564) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868874) (lf 1044959922079203408) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 7674728328156437577760) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 1144026463994478638) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1035953265466703956) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 6789095451536813932558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 7674692312553558081592) (lf 3506497) (lf 3506497))) (node (node (lf 8412526037914533249156) (lf 1080962874132250676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 1044959917515800588) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 720657310414012436) (lf 893029) (lf 893029)) (node (lf 3539303) (lf 127557308317776) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1253509) (lf 138550680018998) (lf 1253509) (lf 1253509)) (node (lf 12550856883) (lf 1026922976333381690) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419557713788950) (lf 1022418282294476848) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 7305631313796454940698) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422740499) (lf 138553498271749) (lf 3422740499) (lf 3422740499)) (node (lf 466969) (lf 8412724216084984234060) (lf 466969) (lf 466969)) (node (lf 1144037465621479638) (lf 78074720927756) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 1044957170078908448) (lf 3195157) (lf 3195157))) (node (node (lf 981886983751221386) (lf 1144034160575987758) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 1135032464785047638) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161895) (lf 999887087736193038) (lf 7584161895) (lf 7584161895)) (node (lf 3490127) (lf 118759604551736) (lf 3490127) (lf 3490127))) (node (node (lf 3288670247) (lf 8412697181293080428596) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 15234875406) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 7969840197942238478356) (lf 8523735119) (lf 8523735119)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 385067) (lf 7896125297933001785398) (lf 385067) (lf 385067)) (node (lf 62128917192781) (lf 1022420479572934678) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 6493974572352735019030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476787339) (lf 1035940073541779532) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 8486484160886587736122) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 124806918537272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 118757591285786) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 98961281417262) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1008923970718318670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976446263456) (lf 7674674273965792755724) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522861) (lf 108862791794726) (lf 3522861) (lf 3522861))) (node (node (lf 1812127759) (lf 8855256909476329340980) (lf 1812127759) (lf 1812127759)) (node (lf 5436416071) (lf 9371972933313251541088) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 122058542530574) (lf 893003) (lf 893003)) (node (lf 3342681) (lf 122059079794758) (lf 3342681) (lf 3342681)))) (node (node (node (lf 172037) (lf 819754097153851444) (lf 172037) (lf 172037)) (node (lf 11142328842871013457958) (lf 1135024766056054838) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1080987069898621072) (lf 1022413883174158368) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 6936804516513626652694) (lf 2023669) (lf 2023669))) (node (node (lf 9597698182) (lf 139647037456462) (lf 9597698182) (lf 9597698182)) (node (lf 11437512781245968597014) (lf 1135039059975864378) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1008925627905540248) (lf 2056382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 210015244730486) (lf 6936804522011184791584) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 5972893719) (lf 981886979388424238) (lf 5972893719) (lf 5972893719)) (node (lf 17047216314) (lf 1080981565829988436) (lf 17047216314) (lf 17047216314)) (node (lf 130307766132933) (lf 999880490666328078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522871) (lf 882802290162434096) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 8043699249423435006004) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 1022405085738827788) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 5682272796012252938260) (lf 1958059) (lf 1958059)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 1080962875541815348) (lf 139271) (lf 139271)) (node (lf 131953274978448) (lf 1144052856032051254) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972369429) (lf 1022435873675477028) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 114359276273686) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715085) (lf 1026938371845161046) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 8043744298613848326220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1044959922616074328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 107762877497376) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 119852807913518) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 1080990361923141716) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 7674539167076483022862) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 103366441533496) (lf 3260741) (lf 3260741))) (node (node (lf 56628540203047) (lf 981883680853753908) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 1022401787338113038) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7674584206371291693076) (lf 16175177933) (lf 16175177933)) (node (lf 3457387) (lf 14899937368) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384593) (lf 102263641767994) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 963872580610719802) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022431476434206768) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 999887088541499418) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1035953267681312868) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857240) (lf 9371954907919625748556) (lf 101717040857240) (lf 101717040857240)) (node (lf 139653010940118) (lf 675616916093714444) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162391) (lf 792723700545093668) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 1144037459110920238) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878448541828) (lf 9372026971011221946454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258153) (lf 7305658328797149446158) (lf 7047258153) (lf 7047258153)) (node (lf 3342673) (lf 127555697705016) (lf 3342673) (lf 3342673))) (node (node (lf 3825541157) (lf 9371927873127721943092) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 1022405086275698708) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 108861583835156) (lf 17114734831) (lf 17114734831)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 112159112134702) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 1135019268497834038) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 124809469149206) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 7231844335302459260950) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7453250302387237781643) (lf 138552156414028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 8412724206189379584058) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 124807321976892) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 127553684439066) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 1080962874132037678) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 138553095569486) (lf 4094124085) (lf 4094124085)) (node (lf 123709555343520) (lf 12751831052) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457327) (lf 855785096081768496) (lf 3457327) (lf 3457327))) (node (node (lf 157231907782670) (lf 837768491972378676) (lf 157231907782670) (lf 157231907782670)) (node (lf 5973286981) (lf 1144052858850623584) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 107761669537806) (lf 909355) (lf 909355)) (node (lf 3473755) (lf 14497071192) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1220741) (lf 98964972617780) (lf 1220741) (lf 1220741)) (node (lf 11142328842320922066958) (lf 8412724203990356328502) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107603027) (lf 1022425977802244128) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 101165136543766) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 123154228576340) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091735) (lf 963882476215320652) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191374874) (lf 1022431477910601798) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 140203773386943) (lf 101165807632416) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825475609) (lf 1080966172666970158) (lf 3825475609) (lf 3825475609)) (node (lf 4094042145) (lf 1026940568519524436) (lf 4094042145) (lf 4094042145)) (node (lf 128108474179749) (lf 855766402102116366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 936845485690978352) (lf 3473723) (lf 3473723))) (node (node (lf 6778429477) (lf 8855355988668131672116) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 1022418279878557708) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 999881590580625428) (lf 2056363) (lf 2056363)) (node (lf 3457381) (lf 13288308806) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598033) (lf 1144013270459334708) (lf 598033) (lf 598033)) (node (lf 3959857203) (lf 8265060181606887161914) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 1022413883576811558) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 10067083286) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027071633) (lf 138552827502678) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 8855401037858544992332) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 15235530844) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260681) (lf 999913477223612448) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 139646433132590) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 139654889193556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 6493974567954688507918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7969876246530466807864) (lf 3342663) (lf 3342663))) (node (node (lf 127005875298467) (lf 1080962874132299828) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 1022418280012775438) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 855785094202720276) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 15571075176) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646761) (lf 1026922978682372154) (lf 1646761) (lf 1646761)) (node (lf 33538930286629) (lf 1035930175722389562) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 11811971120) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 101165404979226) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 138553767026788) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9371972922318135263308) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 855771899526119436) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359007) (lf 7674692301558441803812) (lf 3359007) (lf 3359007))) (node (node (lf 12684894357) (lf 1144039658134208558) (lf 12684894357) (lf 12684894357)) (node (lf 56630687948871) (lf 1135030266030194778) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 999895883829346318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473749) (lf 107764756545596) (lf 3473749) (lf 3473749))) (node (node (lf 7046897705) (lf 9371954894725486215220) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027697804) (lf 1022418280415428628) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129454063665) (lf 14899380244) (lf 62129454063665) (lf 62129454063665)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 125353251864622) (lf 1204363) (lf 1204363)) (node (lf 4094042149) (lf 1026920777310175286) (lf 4094042149) (lf 4094042149)) (node (lf 123709085556881) (lf 1022413882771505178) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 999887088273063958) (lf 958563) (lf 958563))) (node (node (lf 13758505101) (lf 1144026464598868044) (lf 13758505101) (lf 13758505101)) (node (lf 9002857885867424759956) (lf 9371954898024021098554) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 124809469460540) (lf 6510288981) (lf 6510288981)) (node (lf 139105000128748) (lf 7969741125347505913888) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 819738705199775878) (lf 1008906378532012078) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107381) (lf 1080989262411497550) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 118756651761676) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 7969840213335401267248) (lf 3375413) (lf 3375413))) (node (node (lf 15100813457) (lf 8412553066105004310580) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1144052859119059044) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 972855591012335630) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277149) (lf 15570813032) (lf 3277149) (lf 3277149)))) (node (node (node (lf 122887) (lf 98961684070407) (lf 122887) (lf 122887)) (node (lf 7583703087) (lf 8486529194683838267446) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 124809469231136) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 972881983183716374) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 126452897726548) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 138552155947084) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 1044959921408114758) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555359906676926) (lf 972881983854805024) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805780631) (lf 963882476215304238) (lf 10805780631) (lf 10805780631)) (node (lf 175925887434784) (lf 1035951066443415636) (lf 175925887434784) (lf 175925887434784)) (node (lf 9003056068993060733092) (lf 675618015605342222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 11811913776) (lf 3375425) (lf 3375425))) (node (node (lf 125906229436579) (lf 981883680853704756) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 1022431474018287628) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 6789122476433113088020) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 118761215164496) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1253511) (lf 1026920779524898870) (lf 1253511) (lf 1253511)) (node (lf 12282405043) (lf 1135019268766269498) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 1022435873809694758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040503) (lf 6493974574551758274586) (lf 1040503) (lf 1040503))) (node (node (lf 1543675923) (lf 138553095569415) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 8412697194487219961932) (lf 3825655849) (lf 3825655849)) (node (lf 123710025195735) (lf 15571116136) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 8560262115688654241824) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1008926169741606958) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 8855446079352376918102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7305631307199385174030) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 936849883737489464) (lf 3359055) (lf 3359055))) (node (node (lf 1035927981128999046) (lf 8265105214304626065460) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344827939109294114947140) (lf 1022435872199081998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 828743701471100948) (lf 7584210991) (lf 7584210991)) (lf 3506545))) (node (node (node (lf 1812045835) (lf 1144016568860000314) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337380) (lf 8043744288718243676218) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1022420481854636088) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815065) (lf 12751945754) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220629) (lf 138553901244518) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 9372026965513663807564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323098144) (lf 999887087601975308) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195173) (lf 108862657576996) (lf 3195173) (lf 3195173))) (node (node (lf 87971266199692) (lf 1144046255204073518) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023044291) (lf 9371972930014716657754) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110461640) (lf 828740402936217614) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424599) (lf 114361826410556) (lf 3424599) (lf 3424599))) (node (node (lf 15637749927) (lf 1135033562014990388) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 1022435872601735188) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488242360368) (lf 855768601662275606) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba270ec0610036071a70bc04900960b526aecd5d1c2e063c7324d659cda38740c78d64a2a320143d847318a36179433781cf0a911b3e36787308e471c8c386c7dd0e19453e77c8de904f63d3a8a6c035007610741fd514b8a0e06827f1cfe3067d452610990729fff084c7ff51478bda184a8a2c23b036e3bc28a1c329224d1d963ee8764a283066c19f513b836e44ea89ac1b7226944fe12b827ea27b4384899513b8b8e1464328831d04aa0b64295913984fe1ede3db87dd0e4544de108831920e544d632885190b8e08ec107831d0a56089c3da87f70e1544ce12a82d9055544c62d78616a25f418c39b512d8736445a80bd0170c591c464038710a25707946315117a22e016a894c06500d2091a893c5ef0d7544962f68556a247404c39f500f89ae403a3c8c791100e1e9427e512189da447e0cd8ee8a23b1f743db511b8d321a7419751018bc2151a36ac7ef0daa016a3ffd10100b51bbe3ff86eea213052c88447e590061f9431646d78dae016a88cc7890dcf200437351178dba1b4a88ad115222e2bb426a8b42a22f13442698acaa22b2ddc57184d71675444e21280788e571fdc39551118ca21f9e3fb87e70c591e2e3f7878aa0ef19b423290770a8d443e26a8b00a21b1da436ec8010db90b3619782cca2170534884c0d500f1441e06b80788daf1b5c08287d30dd5416602d90590f1944162108078a203440436a51038f1644063f7876aa1ff3f8c19e50fd829e01e287dc2fd21ea12f287cc43f06a60e0287bc0d7034201d4217426f84de09b484a50f58e761d2c3cd50f38d3219cc2f886baa1e31a543d650ef8a021b1e3638790a1db1604875c0d5034142d685a86ba8eff1fdc3bf50e98f5e1d9a873c0d900f143963a5873aa1c70d6c7d550e18e5a1f0e3ee87c2a1bf17ac86ec0a721b708ec11946ad8d221ab431282f8a0e71a5483950d980ee094286bc211100e1cc47f350d5847e434e1248f28a1a30c8c34e86a4a19f423c2dd475f900e1d7a83cc51b20f143362d8863f0999432e1bb8546a193032c05550c786461a740b08fdea18b1604861c20705e943061d68078a17f101c2af8610a12f1a747ee83111fbe09b41379096a17b416402d4fdd8d3a16e410a82171fb91f360538daa8ec31f344018760a17710e423350b98aa21612367c6cf0e0d42de2e78610a16b18f418547cf8f9e167a859c5ef0d7141b683686a2a163045472d50af8cea1ae2856c3771f7142ae34e8161099613242dc8643062542a620585fca14f201c3c846b18d221ac2852c5e70d61428e2f786bea143029c6c747ad8cd61aba365c6cb0f5912ae0798124894f0cd4774448f894e01d4255424d8412091a124c24d00de0922244c48f0c76122284fc6910cce1784356454b8a36152a84ec1ff03f214ea84dc51f0a46076a3e5c6cf0f96167a3ccc6cb0f3142664018792a12f0f2c1e4802aa12b0f1c1e1802a885b10b43c95093812a0d5407d802aa123090c2fd508f8a42148c015508d8cd21aaa3adc7dd0eb5422e2ea86a4a11320143ea50878e22201c3ea5085886e135425a50838bb61aaa840c2430bf941fe28e86550ba214ea38dc0a71af11b36366871a8d931a44364507d8e2a1f063fb87c0a0f7084c1175065841e4192177c2ef0b3d41e61bb854aa0ef1f0c3ee87808d93083c36447178d66417c11746c98d662034364871720eb08ec117507384b20be2838c59d080141be0a1811ea0db18d4263506b886a1192355c6910d5541a63c888070eb1419e0a782f4a0cb08fc11750638fba1c5a830c691042608dc359905f8e2e1f74406505d815e02b400f806d0241416e075810c83b3012c0ec50598fa61b5a82bc26b0c8a03dc167505586960e0a829c04b0a9e076a152c03903f2069c0e3429b853618dc1525051809607ec0ec504f85720bca826c43f099103be07880ef0c89412e130830aa093047c33e8120a08f097c1675045874610aa238c46b08e21912821c037028e01e2820c551074e40ba81fc1a7038a070c32c829ea07b069c0e2503b853e0a6c32c9039840a161281bc04d06a20e0281ac307035a0862819c3a107460fc2000c0090002115c1ae502f809640ba818c3c50b7540be0ee8029070911e623f84790c8940b602683a700f140ae77585f71db140a628f86990ce61912813c16902da0a8a812c17502f20a8a37fc8010dfd40860fc9020a047052c0d050218096069c0ee47538ffe1d4a80fc41900f11cce39988030df140760538192a0371a5c2e886550d4140661d88078a02f1f9c3fb8734a02b01b42545013900e1cc2363c8070f4910b63638808884f109c038842ca02310242804ffb8a3219442e38ffaa01f125427e45398a3a14e2806c67d0c89402e34d83c509991a9e34b85d5078a1a9c31a84cc8e931b343a4500982ae0c02803c8050f49401608a8190a0072024800c8030e653ffe12b82f89ffb14647fdc1b70a593fe60cd8ff785c60cfa7fac40909f93fce34886af10121b1c3c983bb0b923fbc31384b49fe3127c3444fef8d2217a410786ad0b3e2024177c8030f990bb6177807305d93fb624c86631fd719347f4c2e30d113f9e349815705f93f9611d85e9067a1ab47f1c73f100b201c4024fe18d96203a7efc4cd0c860c427eec4cd088a111c0154fdb86a20e227ecc6770d811606036807304a115fe2bf80770b01) (ReplayFast.packedGroup 6 0x46c604680aaa35f169c34f50ad9436291c5168387215946b6269905ca357291c520857f0ac63f428d0c19b1dc945de36384fe90c714a422c87790f711fa68d08863080e248c5238a1b014e1fa452691a91b56138c516838722ed46a606680aca34f1d943cb51a1a342218a8d2c5d50d41468e24f84d109f946864918a47085e286c03780cd014e077c2c38d831ae236b46d586830a8a368c6cc846f095d467e2ea869ea0bb0eec25a47e98fd220343b286670bca029c3598403076e0ef41bb8a33228628b2431c86320ba248c523919709c6286c51c80a714964674520857f0ac63f1c6d68409015a02bc0638a1500460f1c2ea836d07e94676525919b8caa46662e8869ea32f248c50d80a71b5602b405780c9003e0234774811f232b3a540c48e5aa327139450d91831465464685387a5231f066c27f518d8402072a8c5c2090b05460e21b9181877a12d28bdc4590eea1e528bcc0f3023d41764918a4d148e1fa4406917920ba292a8bcca47149646048bd9179148145ee2b1917aa30315fc8bcc6550d3d454e325849f0d09450e26f9109887e131a832c35b0a51218e8328a471246218c8848387143645e405380cb1b3144268c08a2ca203126434250fb84260c02865c66d0a8e1a142318e5ca16b08242c35085819602b283bcf6d0d063f3a836c34b070941964319182a0c3158c342505da23a291c2de85d10baa290450a86490ac614a41ad8a20a07f0c8c5045009892e1a123dec3bb0f793ffe34a90fa8e2f1a4438b4fe584060bc2054c04701513f7e28d9076900f00e481f48038d223f92400c66d21951fde34d906c8feb1a6485a46c98bd21b223f7c5e920c11fb634e8fde8fd71a5480447678a361d9a3f4c69122a51f8e34c91428fbb1a547ff47db8a3644023e9c20722111f462ef90648f93012482e47ad8d221eb23dec69321090bf634a82fc8a5314642944103805e040a2a3c51b0a8d06e601881b886bf00cc1af435d80660d721b0c03306c1026e016809a822f010408b41d180860742083c02f020d0d8e0198362820b00bc082437b808a0dea1bcc04506f11abe34886ae8a93146c2a4470990061c223b9c8030ee51ece40187b28db3201c36c47af900e1ef23bdc8070ef51c9e40387268def201c37b474f8fa61d3a380c7d30e011b863e986e08edb1f4c3e4474d8fa61db23a5c7ef0e991bce3f786f28dd31fbc374472f8e961cba392c74b0e491c3e3a5870e8dfb1d2c37e47838f5e1e0a3bcc7af0ef11d763d7875c8df71ebc37d47cf8fba1f3a3dac7dd0fb51e8e3fb87f48e431fdc39047758fee1dd23d0c7f70f691cf639e87a08ea31cf43a8478f8e7a1e3a3b7c73d0edd1d5e39e875684bb1e8c12e47058f461c12381c7a30e051e76400879c8c5b1fb4316471d8fd618b236dc7e90c591b663f1862c8b3f1f442cf425d8e3a097202dc6db00b51b4e36c805a8da31b4c02d46c58da2016a006c6c500191b0e361800c8e771cec3a5918990221aaa8c3c15705f618ac34882fd0b3a18942cb86ab10121e4e40187930979429634890a485f31a5417c43018d2a0c0217dc69505f50bfe34a82fe89731a4c25c44bd8d2612f225ac693096912de34984b689771a4c25d452b8a3214aa296c5190a590d460268350a2bb011c8ae506f809241ba893c699224d432602390c8a24b147c892514d8b9e453287cc04d21f1428e34c90a2a1671a6485950af8d3242ba824c049209146160fc81d8a13b147484e505b806e416a82ac04d20a912ae02484aaa1171a5c845508d8bce4232826c69b2099412e34e904aa07b07e481e5035812640d2820c1ff2081076e02581da83bb012c0ee41e1809607821c2c04d07090e260268388870701341c14381809a0e021c3c04d070d3f6e0268fda8d7b1a6435e46bb8d321aea35fc6990d7d1ae634c86b88d831a643604fd98d323f620efc04b03bd071601c81c489971a6c26544c98d361322189c69d0625133e34d84ce898f1a6c26344cd8d361332351c6970d4506ce29181b286af14841ab40af808e02ba2aec51f0ab904860248120824b012409241238092048a056c047015902ae02380aa814300d4050410d806e043208fc049023d14ee28e853a8a7f147429f455b8a3e156a2acc51f0ab1155e28f85568aab147c2aa41c38072070a0e5c0390395071e01c81c6839300e40e4436b80760daa1b4c03b06d10dbe01d836e86db00ec1b6437180760dc2185c69d06150c3634e830c861f1a7418743118d3a0c4229ec51d0a79150628e85408d4b1a5c35246a18d2e1a8234fc6970d3d457e023915e9c3b00e470e50cd8d36433284dc04b2135460e5238a2d12460e1c50d837704763cca3b0c7610b3d46061bb8a1aa2ff088c10f8d02a2fb066c762517b86623e7a8bcc923145a291c1c38a1b015a029c8bbc3771b3145d624b8a20a2e7141c2545171831635e2054c0a9011e02442dd516f80b6040c37386d2a2db36b40c58e96a2d7090c11d897ca2d316cc10b82150c8a459e22084430055459675e8f7f09f63e0a8b1cebd1e9e0ce4791516186aa0f3400f84489fc3061c0c0808701411d9e2f085488d671a442f384010d663f843b3515f819a45721a8c3510705457604880aaa2b71a4c34a8a92a2b3171c0db8226a2af1a4c3488b86a2ab013424451538bca199c3594e6d877210242004e658672)) (q (ReplayFast.packedGroup 6 0x4a1604280aaa50701d4179506d874241b2940c7a310151cce109901d0e660bf2806c69d04ce403293fc13f024549f606480ac8de3040c37386f0a4f7063c6ad52798b520c42384c7090e8149de21a921ca4eb099c194925d24bd0c3e186830f0c7a16bc35d527384ce0ca4186523d8b8a48f2938c6e10dd549be12b831705f549b61a98448a4d70eec1f0526993e606dc5c552678cbe1aba932c0f30241498e16c8255055949861079210a4bf19dc19486baa4bb16bc189525b84263f9a92cc2670c8949363cd879921ca203c92647178bd21c5a92bc3b30b1149560db86510a55494e12a87e6a4a31674180524f82ae48fa926c6b10d5e165c3128300a49717a435852498cae1a82923c6610fcd491613481da8fd7084c3f552438cb21912920c1b704fd48fe21b84b6a47b0d6c296523b866248d291cc31f209548de4db8409138d48d618f9216a46709848b4904aa4630ef42f58404a45f0b74344522d814e35a2915c0a7077208dc914c6cd0b3d489e8b48310a19f1af435f863d219d489633c8644a447196429c52218b3212d290fc0850055487608a921b892e119a90cc13d023d438687082aaa42f098418652158abe155a55ec3bd07762af2909c7a30d11484605385eb0465483e03b80730961483605385eb1cd9482e08a90baa4130ef405385eb0801481e12c82faa40b050c09152038e4a18b2900c1fd03bd433e2d7830a82cb05940b18307219d47fe0a684b123fb01c40d051fb82960bca7dac4631f6947e636587fa886301b421851f784c20a7a8fac13f023d3ece21a8fb2a3e7058484b51f190161aba8f7c16120153fde18c8a4d84220bf2519c7a30e692886108825705f2404c39f8ff694371abc80384fe8fff098432244158ffe105250ac08f015d1fa68f8863514361fa451991e7142a292c32a8a211482131c1ad83c923e51fa650d87e923c629345258a2123d628548f7908aa3e3286c8f88a331496467c50a869f0b4e17442638a41144211141ad91f386de3eb28f8ca1b0fd2478c5268a4b233e28548f58a20a3df0c8c8f6c32d1f3947ae32f91e9a3be1ef28f3c3c5098d47961a78368a3c719cc2f886b8a3c30cb47cb51df8f32203c35751cb85c63ac2863c805096a1654355503fa23a14a27f4c37308c91dde1ad85c50c9e10d422c87770ee244743bd852908ca28b62af83730aa9286e50d903f239629342f390c70c8e292c32b898f1442197c355880b0f46477c51c84df145a125c7f451df8bce197c355880b0f46127c7f450c79436472c52685e70d2240fc32f86ab218e203284ec5550ab6168484e91df03b1431e525919f2336285434f8a41077217142d385a90a321f3c10890c71411477e0d3853aa39740fc27284e1145a28e48e584991496195c4c7848f23bb0bb48edc2e31ecd472e81f84e1147213945168a1b0932292c8cf8a15084e10242478fbea3830d2c1c051ab8d96463a8ccc5c5092a193c21a84d706b611641ef875b0eed40fe50d8a33235628b48cc903f149546d617180a71b0540fe331864708721a4c32b91b50caa263c51087951482125c8e585190fce095c81f5199a332292a38ec7830e3946668d58a2d14664664520919f142a28848dfc6490872125c74351bd8be219cc2ae855503fe16228dbc19f0a2d46ae8d58a1b1466138c52685e70cbe46dc35551bb8312390a8d5ca3909da46ec274517583fe0762865c4551bed291e1ae88618ea2016a3f4d17510c21fa403a91bd024628b45258a471436178c8d58a3309c2293484f880d10161f0c3d190caa3570ddc2f1866d0a3611a44008563233629027d9c49708c9218651c91bd145a292c3f48a4714360ddc24c848f10c247047d991bf235546f65258a47237a138c26f8a1b149a28cc84f8809213246d28ecc40906b63e928ebc7af0fe1470603b807500e240b41d98fb2a37b288451c91bd149a28e48e08a46a37b1fa403891bca3ab3b8476984631c41472e845901b142a3a1c52043678ba60d9c29c51bf874246762e891be9d0f0d6c74347e98fd245d28cbc141023d464e0a784b0a2eb286c4919197014e01b40568daa8fd31fa48c98a47233a28b450d838706ee47448ba8fb2a33b138c26f91cb1435464e3f49193149a291c84f880b0f46199c16b919d239319242b18686a327464c8e451d38416161a8c9ca390fd20b5c523866114421394519849f0c9613448c986890f461e523dfc31f062111a61de84390f7e1f1484c90e90f0612f4202818f08d147460a784aca39f11948e1c77f0f291cee39d9186a2f702340574edf9d3e151476f50ad8ac641962e290649d0f13548bd87bc8fd33a1c8e187e900e642b4252858720ef41dc7eb51cd9c86118c7cb4e87a3861fa40368073148e286c2c391cd145a0e1c1bb8f5d1f761a0c7d9814d02863b4c725818d03123a1a8e6ca4709c6137c8e5ca4d1466427c8dbc809213246da8e1d1c3239328b451c8499148e286c1c38377091e3eca8e3c3230655471608b86ef0d89470e51c8a470fd201b48de8a39149a28848e0d09f10161e8c330849f0c961a142b1919da33a29028dfc6550a7146f68dd8923015a1f3450d51bb833628842728a33093e13448bb9192a3730ee420250cba336291c520857f0c92158c86551b7949646d651083bd086e1ef425e8a1502ae40fc84551b3811a4322743cd991d0e) (ReplayFast.packedGroup 6 0x2b129cfc2dd13154e76809871ea737308460e827b17d930d62938c34965b147428f8b2d0ac62caa9ccc6390c7e147c290838309194e5e22b89d2a72b337c669868319254e4e1d98584a7234e4427d84f919954e4666284f71985218e2e2835b10c54c3628e852106d94b4e28f852108de0e1289ec66f0e62073c89e528787520db285cd00105f53336069842898f3310c649833918f1305e65e8ccd08c6305a82cc1fb03b5233606c842e907f057c0ad802a890b448c1a0447d8bb61ac20d7c041035e350a23ad059094106be0218d71008a36640d7847d0576360c24284751b4620fc1d390b8907f19640218d71008a366446690b8890b01146cc848508ea368a242d05b1a62010c6b8847d0576360c0d780451b3220fc22a8d970742121241fc0431ae220fc13d8d6d054a14d485cc6831b5912160d780451b3222ec29984851b59410606b8428919b07fc85c48bb86960db223ec0451b3211f42408daa8aa71d3c3c6447d808635c40228d99208236b423e8da30aa601d403b868305e6360a2a9c47d1b4601146cc80431ae241046d68125035e009c0758d31090a19641b68d9708aa22ec34185271b060a4c6b64485808635c498686831b0511f60228d9902860b0a0d7c0451b3206bc23ac14308ea0b0e1d284ac835f06bc6b4813f008635c40228d9917d22f9c161847d0aa60fec08f447d808635c40228d9917d22f9c8fa8027004a03d40ee847d00ee0e12161c1af1ad204fc0218d71008a36645f48be7058a0b2416182bb20ae11f409041af808635c40228d9917d22f9c0d7847d119a12141628d90890b01146cc8be7035e2fa40218d710aa60fec092847d88fa121432241af808635c496982c3035e4e449438d82a7230ce48288d78a5a707ec0fe906d9af20ce46c1502f8dce040a466cda3008635c40228d9917d22f9c8368d97205e40848208d6d0a7e36b429388bb092e2332817d02f058a0b2415d9057024140be03a8073070a40bc1a982c925a54e3e0fe81dca71b4124969811ea0b704f482d538b834e070a9c4c26d042a0c2a8bac55d22ea15529c3c541040a14e2992c64926494e1606880d907e94e0e2e78421019e0fda98bc49f0cbe4c5c27f5381819246c29bfc60d0c0e16ea9bec3c50995484e3d682dd2426202a9bdc3291fb14de62e69377864249229bac7f10d11480e25e8799101e423230dc1b72405186630d85a10c314dce2e7841d0c21200628d8800a6e304fc09047918f224602363c6c723454dbe27286c0a6db0e8c1c3536b8282048a9b4c43f090d425e2609096a6cf15a434250cb9f5a432c7e752598d3a49629b2c4df20994c9e2e382e3036e4c9a9b1c201048d4d8626f91e6a6bf4c8c34245478d0a475c2a3535d81b2091a9adc6ab0b2e0be2227c7210f461f9c140844f0d114d6634393578f461f629aac243044d44fe171913ea6a7099c18550918b8642429a8c5e725814d3e1ef84070c213ff61ad8ffca69b15d49a5c5ed0c214d262f790aea68f1f2c3835345a5021aaa901d2b704aa480a9a1d11d0f2d1d763ae87b8a683138435c533f840a072a99ec3ad06e14cee12a86d8a673176c960533785ba44dc99ad12306794cce34c86772663097c322532f84220be2996c67b0c894c562ed865f0ad24c54355531ba6362032995c4df090d1ece3d987d6a54b4a9440553298ad24c9e29593230d0d4c962b48528a6471ecc3f9503fa07e1fe2990c14d263f035c0d0531d84ca042414f531b8f6a17ea98cc10f208d4c5e80386aaa113422435552338d3a48ca98ad0890bf14c4e160906e87f703dc07a864487e70fec2d383f2a62309b410a8310a61f0e341a4810525de0d72986c14103fa0aec178530b805a02fc362452f8a5e0fa41b5454d8a9a0e0a984c6090c0616ea983c29102194c162e58584a60719642a04757874e15441c146f58eae1bd23a8c35d0ea21b8a97ed2fd0b0d4a0e03b9282a603066c77052ff80ee4bf603984a8a5f717cc12452f9829a068297bcf7f06663d8a8fec14d23fa4bb297ac3a7070d4bce2d085ad07ed4bc603a81a0a5df1d4437652ed829a12ba975d01325d31cfc19f52e78bee3f5a972c2430be63d040cd8ee909e643b2971c3930da90fb61f283ed0b750b4e0f78031008204b485e42cb85a618f416552e1803a01e236dc7c30db54ab606392ac8de71bcc08b52df81f2191296ec0cd01554b6e06f8104a5b314d40e352d78a6e162296ac2bd05661912969c2c30c894b469388104a59f14dc1b652cd81c20412965c48107014b2604780aaa58f021406380aa8d5b201480986aca58b1d0439f9001100a1ab2961c6410c720b42960c695257a4afe3e78737101a1ab295ec6210c524aee355900305f14ae614f82a30406071295bc25505b209fa95ac0d520454ace0d181b903a214942a18584a18300ec86052b18a6e0dc2957c69d0d2e269618e831913494ab604280a0a55710fc24552a98ee61fca953c65f10054a963d186868f071e0c3fd52a3887210d459d52a1a02e1f7294fc6650cc628ba94ec6d90fe11c26384833ca537189417c5299816e02d4753428d828e0a3417a5297818602e46ab52958736331a949cc39182606345ee5291828e0a8a62fccb918be1514667528f88a6041288dc0cb223602a2946c2b702454a2e037806d05e94a2615b928782820bca119c2130465))) (q (q (ReplayFast.packedGroup 6 0x1324265844729670f2c01554b183ae06caa57c4450792131aa44c665291152b601c8069006e019c179829aa9574a4414e501f883e407a914c3bd24524842952c569254a11f2a54d3110389529e1058588a637176c2df847d0ad24c6aa52c317036e525c9ce913ea93b0c5c2df949d29471b3ca4b54a1863a08ec1079158a93f497c2d79352a1c3073c87087318ac61cc2a4ec1b704224d52a4dc1570d621abc2cb85950c463ffaa4cc6510ad25252a21c5e9014e510c3555361887e4d823fbc6a50b4e1fda9a3d34704514d669ac85faa227108c889549784ae0c6c9974b478ad22d1aa4ac2db0cca1a1a959c1e5256548ae2f5922aa44f1a7491341658d3a0592947c03b251d154e1cb8552a7cf0e349f34287828e0a1a909c65f24254c9e3289326a43b19c490e51698d3a45a2a43c317290d1ab618c86aca65b426c99652fd87664bf295ec593257949de33892769d0f193c743480783f2201aa31c3a928c5441e0249106a7ab04cc9ea52438a3a490a829c1ff20a5472633091c8a9270eac256547781a251daa0fc205283d071e10281c68a5f0ec4297454d874e153285ac3b1216949261929248a5b3081496c53ef829a4fba9fbc13d27ed4f8e28293e2a5af081496b541d83fe5072820c50b20814c962df9324a60f051c98348018bc62002989c0f526254d362e5934ca5970e8c96552998402071294bc0b925314a3606292968ecf050494646678cce1d9a3edc6670fb51f8e33b87e2835f00fc0d748bb874222eaa48c3ab2619523e1d18350a30b069c8c250558742415281ec0392079517e18b823f290d36060c68d80a6a70ca49a9426584ca517aa46d09504de0564188548b8e721e6425d548985ba1a1a89fc64d227d446609a9118a90f4cd43ee43678af60d9aa42d40b0aa9520e2e38b3d23362d0aa40c67b0ab951fe05385eb0d562034831876528fb08dc2ce8404a8f70ecc25850fd840e43f2a3cc36b00460282a3bc20104a151d610081c2a8e708242c454718fca1ca4155546f856a4142a2bc4f528ad51b61d784aca83f0eb4a0f546b808204bc36a52238386488c0e2546980ee01c412352e1819a46c2958c3ad2561071e29b81c6a51f107421292e106d10d760708135251d001e019874b0daa001c1ae479f8dc21e7aa33c3cf085151968de857ea8c700ec06983eb00f200741b5543581a650d280cc2092031518604a80930b7542d630790b4a8bf098c015545d80520712a2dc0cd085151662e785ba82c7058c0155107827e441aa2bc39508a20f5c2a9c55306b9515633a91268fff1a743ff533786324cdaa29c15d02b2423aa28c3b907bd513e1d18382a89b16a4350544b8996133421f84eea89304fca248121088e131aa21d4430325512609f944781ee49942665445887e139426354438df6203aa20c5ed0aa950fe402908c9fbf0ddc2b18fdea5b704a496d543d89020482a1dc141056e047aa1cc6dd280150de01383809657149c595543587d6028296fc0fb25bd50ce1ed942f80fa50baa18c07300de0682a17c0b3013550b60198395217950ae1d28078a85314240d0542784e60bb2a12c3a907d60da238ec2550e3945ce1d2814d08de45ca88bc07f017e445ca035423803e0282a10c14d09611bd608b86f506f54cb601281d903b609ac996541f8a6e16122a9c553094150762a881dca8370e8c1c05419829e0bcaa0bc14f27e150561d6836ca82703240555411829e503e1d984aca81b0e9c1c0524384be490aa05c34b07420da2a04c3ab0951501e05f83d9013550161ed809aa80702fc1ed940180fe026a9ffc20b00f14ff60a680c903414fee1fd8120858f0b041638644a7f30e941c053f781d604829fac2b9056219129f9c6770d794fc610582f4a7df0ebc28584aea5c7011497142718022006403c41ab835609c2149c00f002e01e2142c293050a19129f6c3dd01354fae0368071096141061d79040a7d30ebc2378380a7cf01141a48a46852b082c2c24287821a0a1c14a86448113022404585baa7cb11cc9ee53e3875e050c23984a8a59f0eb4967538b83f24e2a9f0c2c520a11b5e01786d6a7bf00bc09a839b0dad4f760a19264a7b700d406780788fbb0c5c3ee46ad84221ab29ecc34f06dd443e8878b86a7af038422b930e87cb034c1f2808b01414f56070827b02054f4e0368075085e173c21452d7875a4b5a9e8c53505494f3e0a184730241074638281d0a79b01c4037836d279700a40e353c981c24f1e09a84532233041488c84a081ef11ec07b8120a0df03cc83753c5804602aa80ac07120294f0e0f281a303714f062178429277f173c1fc51c18742470280cc0d920314ef6019839721792fce5f9854517f54eae2318c1898ff4eac634833918fd4eae19a833718cd1e4621b8790988f4eac6238c7f04fa2fda5eec0b517b94eee40286aea7732fbc09a8c3a968f159c5a348bd8a3a147c45e8563117d4ede13c8133020544ae1d784b098a731148958c52a76b04e40988bfea767052425853b1818a02dc5ee53af84fa274a9d6c2a913094eae9d58bf904ee2fc29d5c27904f63122948c2ed25220bca622c1f103d631129d4c0bb01862efa8b7c02f22dd4e9e375810298eb4d5c2fd4c63a74e31d40f38c62a74f07d40f58c56a5a70e9496953a597f6118c5f553a380ea01dc17a53158b7e4c529d0cac70ac6) (ReplayFast.packedGroup 6 0x56d428c8e35a6761fc2393d39f0e4e1a3c3fc87f10f6a57542c6933b146e38d448f533b8cca4cea2c6c5190b1a53a44b455d5922a27c471ac5bf29d11c9e2af85690ace28dc4f88b890cca48bc2f887f10aae1c9c71a529d8d2a0964332929d245d574e2689182aba3097c08582eb053d573e2f885548f4f13448c787a72132493aae6c5690fc253a611f94e8ab970eac1b855c9862e0b8c97587dcab8f400489b55c58f6a1eaaaa5c74322811f863eb87d50fc2400438887492a95517e171945eab87055ca7b51ab8cca0b748d5519189a2464491f55c1807600e42a055bf83360d0a8d5c68923561feaadec31d22715336191864b15d62844a66901b15cd53362b494cd0bbe2502adcc675090d5496adc95252b770c744f855b9863a262aadbd0990f7956d634786890ad2199450355b38ffa1d248a055b1819202a29cfc2e3273d545e54d8a972a2e24c2917c665245d56bead78a9a9d0f10dc74355af940a549454b55ada746464a758ceb109ae13545454eb194ae134452a4d7d9afa3ac263ac23f0bbe31d2ad5c4472015437e10990dea43710d490d55a9883a569e2e795a5878a0fdaad1c7a329c514a634284510a51110e08e844301f9491e28d9246ab43125c687958dab1a1162acfc67d22d15676a05853888330fdc20c83f8ab37099432255998b3618a417c5597806a00dc0bf559584c21efaac9c39d0da9564631a84ccab1f0d6ca285355841e4d52ac6c55f06b214e2ac5c18f1b4956262f587ce949b054c526444d8d0a1134992558782a63fdaac2c04b009a1572aa5c23f0bbe5564aa58232a4c308ec930558385ba538aac0c2e305ba263aabfc2e329c555f612495791e3955ee11d8916aaf308ec4b155778cca09542275575a21a104aab9c1a703b555c62ec85670cc21522ab7c31f23e54da633a9368aadb05849be556b82c24d92ab4c153032d3b0619c8ec0aacf03840815565805e00cc22f556385c60cf2ab0d0a70f79557e0ab94fcaabb08447f3553b8a3654eaaadc15729ee43d493750178d2a096489b8671202d17d61ad864f0a320eec26a85c1223a1d6c3e790650bea0f7aaacc21305f90d9e32c8366aaaf115476d55558b8e14a2aa9d13714665222a45c21329151d763ae926aa27f0bac085811b02a11ede2e483170c9606dc1ad913f0f6e14b2aa8c64b0e421e8c22782810d12114c6464807900e0a6aaa7c43f0c8949ae26a926a9a1f192c687472384220c5c1138723227d5536171953eaa97062c1a055498cf6156aa71c64b29c554de3259536aa8f0d6c9925545862e44fa804d30306b24022954c5d524914026325853b0542157c07f92a89a1f198c8044d0d9a1e0f5c686554380e61622954d2a908b94ca620383f0a273170c0db8569265214ac3129138aa8316fc2b485f88f6717742b485bf06b6102c99287b30bf154fe18c9335292d16662cc87e68fa3177c83187b50fa254e4848553d8bb2159ca66553b8cda1f9a83ec22f20fa152263ac5bf0ad231d4a4c5539839a4852a9bc51b0cc2531aa9ac5f10ce6155aa99c0ed021954c634a87950f361f9c872859b0601113e325844eaa5f0eac1b454f789aa53da899c1571ffd11a61bb8469100138c627094b49bbf38c48998ddeaa0716c4a81552d84864cdaa95c243068154a618c82112915549ea648166aa4b192c1ad94b726464c92a91c16701da061aa45c43702ae13541dd948b1fcd0f461e885fcaa430d3ca8f521b8cc6486a20cc41906d9547e1d68368aa3b484458b551b804e059aa8cc31914bd545e2ef823f1ebf0d6ca794d119ebe0f6468850318b9e40c2a78c4d529e1494e33292528a7b502c29e55158cf24492a89c0a716515446039806d048d541e28c9506aa1f0344050550d892e2dc2a85d21129fa542684c8712aa0f171ca5d55058b921f3aa81c291050e06cc8494f57840e091a6c4c3371b113ad6079943a9c63377c22984571ead35f66be818d1c61362671d818d1b1136066c08eb4a26737642288ddc9c6b07348994d819b0238d2a80c4531e9553fea7d91b0a9fb10dc1de84bca153177485454d1839e5342714cd73031a38a2a7dc06f00da0bcaa62c2dd298953e626484cb0c8616e418843ef9736158c5d043e787ce0fbc2dd54f18c9e0d6ca7894f7886e53da994c5bf265153de1dd84baa9eb3d1478b83371d6153ce2df8569264a1ecc2fd54f1a68614b2a77c5a129db16b41f8434d869a0dbaa75c20705e55136a268310a9d3177c2fd54d3830e03447f0472d8e5a534c1b454e7869a0da2a72c3310619016e02d876f08253c9629d853f07420d2c2e983689ba33c9c6e884531e49538e33184970d1153862af81b50a75537e0a4810ca9bb01341bf802aa9b701dc25647af8f5e1f52a6cc143024125fe121823b12fd377e7b28ddf08aa3d62954d2a90d09535e06c825086ab0d5422454d58646406aa69c72d00ee0eb40e1853aa9a319842ec85670a92475c34354cf8b8608a2a66d09126ae5222a65d4c70fe5152e2f1837708d2152aa64c0230891531e34984370fc9531617189908e5b15049c381c285570aac11790630e59530e77d82251a2d53062af85faa97f08fc98d408fa2f602bc0478310a97b062c6c554bb8bd608ec1079228a0e719ac40290130d56165c8394165878a173c0b254b9a1f240dc26654b78ad25222a5ad4af107e)) (q (ReplayFast.packedGroup 6 0x185ca3d8f5709124e1482a934d11751d5e2e786110c2e5444a3d848b091211043ab55dd83f6091aa9dc32f1f39239ea3d902d0911232617b800d065e13b47ce42a5a8d218620aac09f07ed003615288e7001a54ec19d848f273e0bb40aa864b119210d424b8c8b190e232c94ec32302c21a9a465c99d1c6a2812152c8e7001a54ec152848f2bba163634a939f05da192c21a84970cc6538c64387f3253a1f9412b898a8677123c9cf82ed0b1a3d9a006c8e7054a05541e2800d067651148cd85d50d4a0c548cf8635099a054c465848f1192125c12182491e79232e247864b0d2a577421a84970cc6556466887350f461f9c68782570ad227c2464ca811192232caa155dd93be517c4ac433b86762a740b09274aafb1fcca715543864647caa9dd26902a9542e0b09234a4d30f14a2252538cea139435e50d9892e3e0a5c4c07121b123ae7708da3031a394a473c155078a511495482a5001a123c12182491e7a163624b8b60854b05541e2800d288a123c5af8497049225ac11d8f3c82ab05544738b8911d610dc349939f05da192c1528c910b1a27d44b68a3b29a2199412a933b28e22e4c3f881cd0be2522433992148b1b466c2c650d5933a494c5024d9f8baa43425c4c00d02aa23ac1528b89153a25b419490d4971300348cd8b8891d72ddc2ea95fc854b00345ca919b0549239e00692a916ee2e54349896d047e09242e18c7724d10dd618f949e82ab0554006833b0baa1a948cd83152a1657ca19dc9f5172a517c4b64155a552550a006c00d0bde0cec1e285cf0d3205548cf86a5233618cc31a832306e9055647488ed153a05847ee90cd20610036006833b0bde57a4247864b022610d424b815505da4e7c7b341558bde57a408982f7078a173c34c867702aa467c352919b0c6618d41bad0312016024c10c817300520fdc1fc825b88360db20aac6630d2a27d44b68b1b05c6095caee82130fba17ac05387130fe61cd411b868b2a7607342af91251725044e5b0919b16b9003619d85ef2bd2123c2e7924916c210d424b86630bde57a42e7924916c21a6418c85cf249225b458d80a70bd6084c47588e709660f3c86d87150e261dfc800846508ce3fdc17c83750226054c0aa825b001a433439e903109b628546cf4b5d93be52945ae471d8abe449219dd5ef0676173cafe957d0e3a1a7c31795e48e3b10dc349848f0c9627d454e8b6105c61f8c24b866305da28ec643871d241555f62e79249153a2d843f184970cc628ec4b6820f0476482caec8780aa1757ecafb55078f46343a395c4e91f9d0ceeaf794550b9e55f4afe95070fc60cec8e386a486774e7c4fa8a3b0cca095418e8b1b12da17ac053820f0476436ca85871520c61cac3a282ad03120ceaa83c693153a2994498919b2a0e2a5aafecb7721a22a2aabec6750b9e492447488ed16ee2c6c54e831f04c225b4107823b2a16054c91386592af957ee21b95f9842245daafbc9c1294a2c62af9c9e5294a2dcaaf7d5ef2be2055caf995f58f3643947fb55f3aabe2524a6589c0aab355649378914abe3257c4f294cb85c6532aaf7c5cf2492550eaa18b76abdb10dcaf5c157077a084c18c8ffeabd3139485755e78cee1aeaaf2c4e92165578e04f8246abc346a46c555df85c610d433194e30fe657768008695062e095caedd5990fc9576683192111635575e11d9562aaff2a04abf899cabab029c6d055bd82c20ca491a55b5926249845325319886a125c33194e305ae4c642335581aa124842aa1c96d041e08ec0ab9542aafb25b43498b8d0a32171c9345543aa162c6aa9fd4fb1ead49a6a5d8b1a8dfb055ca7e91772a161e6c19b86fd203945de1de91329413043c5044b8b87520dc2504c2d7208d263e26891772ba5247e9038a33245d1c9e2689177247d0a962ea9249123e263c24f8b8b14120b8c93484d10e4e1e9c15254cb8476521a152c55f0cee2a8c2b181b7155217c42ab893704920a9411d8eeea4d354fc5484a09893e28225c5c49f064649cc19481531716464418e957c971709244f5957b09a23c9a504c9eb0f4e268a4c7c91f0baa49244f98b8b131e529454d498f93e60c74934832326a608544b58249039208ec776491f8baa49245c8849f131e532c504891f2a7f52945bd491f893e0bb4325843709a2247c3f454cb8baa4924ac082ed0646092418e8f4b1e2a1344abc4a098c962a8c5048a910a321a4c21b8e34931f127c32589eb131e48bc3f990992ba6271a5c8d5810c962dd44f98b8b14721a4c21b85190cca095471a933b092e1fc45af9489239219d42af8b910be2155c0e69470a94f4b7ca3081669c6b38d491746c7881a1b1cae9549986320be2994c3b726513f2e121953e8e4f1c9c9d195ad294e3f2a7b4d55f13812e262ea924917123da454b8323065209241219135863a3c727b4c64b191b0b8cade4b898d2626744f8832326a614642df8915041a08fc2ef922913811c9e3938f64923f0b74646929c8e4f3da433fd47b0766550a2c6c5d52492192c34984370e4e19fc19186a10c5e163233fc64b133a2a5c502949904aa146433294ca8b1b19fc2c6898b146e44d448f458da9121fe43f887b52baa163499d467fa73e157c2b485670cfe28dc4b489f11712095411f85df0be2155c0e694710b360aaa393d39f2b6a0c8c350862f0e4d56d64ce8a97140a) (q (ReplayFast.packedGroup 6 0x192c80d88c91d622a2c52b8a972a2e28f62e2835b077617bc2e687bd0f2e44743ad8a3d20c93d1699e837107521842464cc7d123e2322640c15729ee43d4aac4c7d8b9a1a9251ec55f269d262e9d183709193092418c8f228e3b1c7454e83151191247e121823b12d523260068aed16ee522c4b6471d85aa0a92353cdf51f9a11547d542d586322a72152c00d222a3e12006c8c90e3a4a7415282d5273e0bb435383152aee1a4432f898b001a267412a955110161aac2f48930801b55dc4c5865f0d4e0c5415282d5273e0bb4006864b04b241cc31687f1245e112c1968f508d4f0a9416a939f05da003432586a70d22197c4c592130d5e202c1968c831ea2112c3f3825921a91a9e464871d0d4e054c15282d5273e0bb4006864b147a3d1454f8f4b190231f4225891e8e3b1c7418e88c90e3a0c5416a89e5001a3da47a250a1885a53f27b4d01b21413d1618e89f68e3b1c744648323054a0b549cf82ed001a0cc47a24c7d801a0a9451e82d513ee09549cf82ed0c9631f499d8e350e3e5404140471d91920a9416a939f05da192cabb865f1316576c91c8255151655f49538a990cf232447b4871d1535576e4ce89e504b210dc316498b85aa0a944c59239140955de16a95fa91930b5446451f1aaee47c24a4c461092e123c7b342d592920c7c152894905aa0034a63c26102c2539216ad2a9001a0a944a48b7705aa197c130831f29ca054c3578809213253f458d52218bce1aaa8f0c7e72132488238ec43705ba197c348864b298e51c43f981cd0e3a5222316c6910c592526152800d1292118424b848f23c1252695482d52bb62d8432f843f1292402aaedc00d25520b5432f82a50c960cb454e8cad2bb628ec12c94c710121abaaedd2a916ed523621a948c85ab003416a50818b864202abec65f2afe4eee9dd87f0a91b55f483bc6952002576a83ac5e90d552d8e402847c93bf19ec892496f82da3b82152c2a52bca25bc5b1948d253a0c8c4ef901b0cbe1abc40587a329c60b8c85089e493bf197c4ef895905c64a925b1c2a512de579483b8497086a003432f86af101a202c831877f0f46119cabf94e3021e48e416b832f122a0b2c10985e920e925beaf2948d054a00344fb82e312de00345b155e5a5525232ad1c4970cbe1abc7c08edd10160cd4ad155df9dc2394c0c48e8ea91b0034152848f291a2d82a81c4eb1f9d523624b84ef1f9d41de4ef923915012d8e3258b63153e577c4fb4dd7831e368a58ec3c5289514b62b4932508a21a12152c2a5087e0034296865f20161abc4049001101a418c0b081531fee56d24a4c16102a61abc40490011fee2a72296d00b02c22a7caf282d5a5522e5a152cb1d054a197c83b82d50646406c6eb90a105c61abc40490990a5a460c95289488a5b197c171864b0646406c357880b0f461a24406911d08a214b4952c31d100514b64b481b70b8e14b2850c69113e2245428c85c7297627026ebc95f13ca2dcc1718708963b0b54152800d255227dc171896f93ee0c8c80d8b8f12de1c2618e94a104761c2216ac2a50c960b5458e8dd720ee26748cd8c8d152d3da632f864b254a466c54b4dd7a4724aa48cd89f11ba3090c98d42d5a0ee57ec7b48a9b054a57ec32f899d05c6192c49885e90d56202c3d1868909262a2c21b86910baa1a5c33e800d065e375c9458dd105aa2a6428f85ed015213b48508a6485ab197c343855f0baa19f48e49503152e523416a4dd18236416c861823b1ba1375e7a88c8308a61f9c6eb825320b60b3a7b4c65f2472279448a85e90d56202484c8f68a0eb073483a55ff8c6e094c350831505f157ee00695ef953e57964fb94cb12dd54de2169180aa071a4412992471016427aa46c655271614ea91cc65f0d2248e295ec735257918b62cd862d0fce439495ec80b26b54a9e84f9537101148e61718257062e4414227859b8b364af2882c80b24cd2c7683b800d153e2de400689f702ae49bc39c879929fa2c7283bd2a905492e56216923e854b00341529077172a2a741338b95153a27d45cb896d05c611f411f88110e920cf418a84ed1636023c3e65077801a2e5454e84ed04be41dc18a808f1b56432e58d80a712d941de18f8f86972b2ddc5cb88e99636055c926955e854b0a94464c00d0c07129c4fa8b9712da0b8c95344a7863a27d2152cb95001a129c47683c30b5a16e42da88e90b9e232412f867d153a13b418f92392b2a52340ac8603054a0bac17482b52a0657bc0d9861128f64b3c865460384be046c16281b30376180c2e786110c2e4b3c81dc247013e0fca473cf831eee11546f44757875a4c32253c00d11d219f425384ed054a0bac17495ef2bca17b4afd807128d2239c30c42a591922a7418f88e904be19f416882a50836201c08595ef03aa57ea152c31f0eae17b415280752a22042c81d8618894f00344648a9d063e23a412f867d0092046c25382e9056e412c2d784ed2bfe180e20d9104894f046c024800d11922a7412f867d09da129c152841b0c0612c483b42a5ac0212c4a3d82a4ac033e1c7b69077066618147a044a791d257fc21081a11f0e129c7b655ff8d3a173c308861728f608241238071270a4c342dd91690c6a196445d8486abf712c4afd55fd8c6a1242afdc48b091211041c155f39dca3dac19c8f3eabdf106c21084b122aa01e2af2c5cf0c22) (ReplayFast.packedGroup 6 0x125c6458c871195044e07389f1054a0b5451c848f05aa0c9c2c6919b022528e619394450b5a471c38e49f181ce0b541928a3913e22a7251cc0e7054a289e33a84e514230cac35e49f1891e192c5b08435092e334480b8a3a85130a24322496d8b922a5c7fe899c923f295c4d894a515cd044e5ae8a8081cf0b54073832713e2123c0068113092e3f348cd896d1be6115c7d4933d06e201c403b83a9048e186448f8f3c92db05dc0b8905b2bbd044e0898a8092d3019403381a12b2d250652b82112bfd0b9e1718fca84834004acc82ee81cf0b5419289f10cee039c1738b610cc6125c15284450cee097c247800d12da1e8c68794e30abe0b5c4a0896927b2090405687c9015e01c403782d100420e04ae781da92d310cc31a89692012570429c81bf23ca018ca5a49698b421ae24a0c941157208ecaea90851e750b9e16a8325091e0a9434d800d2486131c1e5834d15da2d840578497048309041ad8fa6848325a4aea8b1881cf097c16a832504e627c42478677054a1a6c3258b61086a125c331896d0efe1e8c23384651a1e538c087804107260b5c17282e719a2335416887e701ce090450884c11d1e0624770817722de37ca508c2d704be19dc08782d119a609cc9219333207a0a647818df305a64e9a120c0b10482577479e496d8e2a2a744b690df163527c61528949887e139426385ad2bd11f86272904c85ab1f8416a82a511171a8c31a863713e11f863f082d5054a222c253826102c20c3419882a505aa222c0b084a72b2a16e44fa848f0fc228ec4b68b6105ba08ec24b89492a7e3cf24fac43f09ca133a445c7e105aa0a9444594c705da4e7c7a7488b91160b5415281610fc210fc27284cf0b725654176939f1e991f863f082d504ce0a944f886350d4527c60b0831112b316e426647e185aa0a943f084a72b7a25b45cb820f0476197c2f486ab2bb220323f0c2d504ce023c8658d8a85ab256416a87e1001a295c2e4865f20362a5c532851907723fbc498496b886a405a4acc3190fc2084416a8f690b92232491c89c115d20b5248ac039006e0a8a464c5e707724b023f0c2d50fc22454464800d12b2295c50282dd12d6406cad7496b93e2509c7a7495992b209244b5952d048627d4513848f092e3c7a4fac675065627d24b5ca3913ca25aa4acc5ef0c9600344ac82a5203627c4af48273091e16345ae4959942254b4aa9933715d6157c11c85cd0c251f8616a87e1122b2a7c48a8ae913ed24560068aef0f6e406c5c747e18fc2232618c831d15d226723f0c00d151619dc4fa87e1122a123c4644915926208ec33b82a50d3610fc27290b304922a6c63485df15ba3d7c4ce8a9705c619549fa8f148fc300342e48915091e256411d94cb13e2092478f849716be1f848548b0e93e317bc8394959891e43644ac49158cee0a9421f84e52166092448a823b18d22b74a6589f30bbe3d7c80d89f0922b09244b5824318d22b74aa6891495bb195c99949f5a24e247c4fa4a8b94ae250418c901b15ce52942e389b10cae1a842e695cd15d527d689382491e390b5616a8a9d12da28ec4f2c23b266d257e80994968e3b19d49b742d595160b5438e8a9d12da532c4fa42d585aa0cbc7b948c9a1b22a0238ec2d5054a003438e888b891e43645b0471d92da19dc34d843f288a490c58d83cb171a0d3405380af06b6361a152c71d11920a9432f800d23d2197c4f2471d91922b74152865f16f21c74130895f0642222c15286a929c9222e38e895f06420a9413088c915ba197c445831116f3054c5ca86ae91170a94464865f23d20a94006871d12be0c8435486572ba20984445888d1282567c11d848f15a213ac24b95a321d63cea5bbce291d492b764af82a50cbe1c7400688c909aa0c8c351865713cb26c417192a5128123264af82a50cbe1c7419186a30cae279417188c892bf003488a82a516ee2a2c32f8ff312d92326952895e854b0a9438e832311920a9456e8b77062a1ef43cd89f512da1d24aeb42a591920a9463a8b9119022de25bac5ed16e932064fb82e309aa003418e8c80972331d415288c90e3a527c80d82ed273e3d3c9cf82ed001a54945c885ef0b9a3d147ad835b2b7531d61528ae98cae1a8a152cb9715d20a9463a800d222a3daca7d90231dca0cdc7ab8f3e98eb0b7451d4ae9a93e1c72464c8c90e3a0c8c5454add863e1c72464c00d15ba10dc3498aef0e3a192c46489b105c62bb480d949f12822b9c50882ed0a3231d4332825526762524575947121c21fc456885ef039a2ba4a448675242923260068aef0e3a2a2c9bb949f0b9a533238ec71d11912dce32f88e98d5656dc404471d8e3a48e44748f7516e643544f24b7396e60c9447450f588fa4544aa34b738e3a23a45b98f7521ab135421b84b6a0e7406c2e68f450d423ddc32b835b13e12dd62ba94850a712dce91c89e50cae406c3508b730b9a37445ba4f75a47200344d883251ed3003491c89b10cae406c3508ae70b9a37445754f4b8b9a1a8225bc157249a12da474c71d11d22dda545c00d15d91c7638e8a8b153d3206577901b1e962e3c9d1835b06e23dd2545cb79001a54a4577471d8e3a23260068a5715161ef43cb90632b691c764648c810e393ac60ab8e769903003419283151d62055c64095591362250439b919b0e1a52845734eb1864a57c2464c71d001a))))) (q (q (q (ReplayFast.packedGroup 6 0x42a26f6c4511bd90be636782f8a17301b421450ad8ac62bac9919152a1531024a2850778b4e1a82643c5bf0ad248949ab8b5896df01b42154b598bba10342fc496b87721d8238cd0e90e311cb675f818d1b1916662e88655093e192c3ba87a32b1a454a156cb6f06320ab412c866505ba509c2cc872d162625ac325907716b52c4e271934892d71cb4325896b290a003483b896b290a003415682590cca0b74a1385990e5a1734924919b0d3e18bc85984e313ba52945ac496b8b32173418a86a48e5b0b7417b82a70e5a0034196934e8e5b321c39683190c9625ac5894c878e5a0c6415690f1170d1cb62cc82dd05ee0a9c2e6869f0cae0bb4396459996de321c32583190b3241de2708b138cca0964589900120ee481c21990ac8f07084c17c459986320ab416e8c870b322e0c85484e316b64a8ca718783243942a632591e3170253444b24f1d8b8242a2656c19b0a05321e2cc90f12a5a2e924b5c64b21e20bdc15384df065a2dc4656896a8b3316645b7c00d063252123bec5dd081a55022ccc2dd0c960964153877d273e1664270900921722c4a2ccc599190d2c4e16e87410fe60cfc917819925391df687882dd0c96199412c8319284e522c8cd877d200241dc903843302a64d948058b6916de2c4c3d98ada8efb0b7432587410efa1fcc19f922f0332124c28884df28e23c72a45d0f10b3254b45c2459985ba0a9c9cf82ad886e0b74325866504b21a5483b87290e820ab419f81892a62166417d539f862a4e7aa42c2dd2b664d6aa38d4b716dd509e325948c990f0a9c16e939f23360c94a968b7b190e27aa9cfc6a30cae0bb418c8f4ea1e34e7c87853a7873e11d29cfd5c710114e7618b827ea6df0d2c1b55251a0024264928536989322cc29b3cf6b1ec613e475b4ff18cca2d2c16e864b1fe14d6e24f864b245d4d3e0cd8f531d8a4cdea7d9022a65f10342fe52bb88fa202c3d1931509ea4892928d25109794a9628c85c5254928ee51d89d2a54f16b41fc52a58d2a17a410987ce990f192412c82db036e525c18d8c870e694a762498510a49b1934a4a52438d2a08442e187cea44b19249b352158f464af28f8c40f1351478625691af8b9e10741d983ab29da4dca8b7d53724412e362f68b8ca1c304545ad50df801a2d0286cd1872006526a86ad0e510221ce43cc84390d56165425e50cb93ba54544f450b982a642e2856c153099141ce24f800c8897112c7b550178bce271a804c4c9099618d48d74ffd829205fa7bac5e91ee93fce7d3814f0a213f2e2d385ad0c253e9e288946d0a253dd62f3894a9ed303b4a6f45598bda15627afc41d0a252bb62f38aec9e7702741e383f686cb174c84a836500553c7693b8b68891719e4245436586ca0fc254fc64b153d38a60539230972b147c5ca4e1797221a7a6c3c665092e482a296c64b0a59320600c8c80947317b451c4cd58c960d6c5874cd18c6a169c2664c8b824a12acad54c878e4209fa641c5ed1191320602f810c98eb081c8214b8d8b9615d45c64c698962123251dca3b08f92e5621f9224972318d42634b8f8c5e449a5c6d59d0ab128b61d1842887ff0ee42fc8a2d07fd2dd62e6865516e92de61fd812496bf4b1c97083f69473172c51c4b5d876210a258dc153201528161098a04963313949b44b0f8ad24d7c992488b8646222a577c321209616a49bb4aed8d2a08441dc950495d7192c8564ae7839e55c256ec6930d56202c8f088089573147c2bf8cde953f10d4ad04a9d84ae08440db82ff273a0a0a54dc5ed0cf6232254bc5e904264aea226c43f201909d62b485bf0cbe192c406880b089a44743d1852b04ea1a1a545c16b07ed2a063f38795096911362b485190cbe1a44325880d101644743d1844d0fcd299680987b08b331cd42cc84bc94af1e5c11c87650c2e101c9044a3b90124004a4b4a398aea184a502c5eb07721f2a4f9c3bd2b1127c6ab4900a8a73172c29c496d86ca0d5a4b4d4af2966131a4a0c80520264d6a333c5630ccd247e3ca88c98cc6125c21a877f0f4611945168d0e90e706040c3808702cd092e0fd824a8a7714ec4d8472d865a3d4a301cf831f121a0c7a7453b93e6102c4e0433b8cea139485942d58cea1912152c6ad0e0d039e2e6869e801b0b5419d83250646039c18a800d0c060cb49cf82ed1906197c348939f119226748f88a04801b0b5419d8325054a0c8c18a86030cbe1cb40a9815f02b60034357880b10121e8c8008ff72afd003632f82a50d360034325843f0cfa2324439887114ae2674532908f05c6179c355880d1016447439087a312da1a1c32a85d10abe191429d8253036a09fa464c00d11911cb6301865f05aa0cec1928323062a003439686af10161e8cabf88c9a47208444d885c911922702396c2a506764334301865f05aa0c9419183150d360034325843f0cfa13342d383c90d5e2034404911d20021cb432a891f0b9225b410888c92bed1cb632282690e5a094c4a0932f12d9180e16a833b064a0c8c07395ee8677039c19d86028b1b0b8c32f92a486770b5418f80e705aa0c540068a9d15da2e5c58d82110227172446440e7854a039c0b082d506460c7c089858d0675232e01d80371bbd16363f082a48227039c152816104ce0ca433b8e17062605844b48fdc81cf0b54152864b01ce27c4176939f1472123c0898a81086a) (ReplayFast.packedGroup 6 0x48f410988c90aae15540e687170d522c441bf8b27047218641978f9d27d23e5a91ec65f04ea2abc2f685570aaa07341b9893928fe29b28d3c83f201516762d782190c2200a4a0a421d8b3a08722cbc6b10d5e165c94d5199842627ca823c4ab0ece048c9fb807329520a6a81fd53109791cce18c87329fe3107428b4b9b80e24bc2382c5850c31117e21b835b09aa117a381c7050e064aca378c0df02521bc25bec2eb00f12d3e34885e707724afa3aec35b0eba48f2556c57f1fad11a6336846895531a4ca5d437586ea1ef2550c0d908552a3e30585ba899f18dc31a831f02c20c442dc84ce950b17bc9a04975a2f636b2466c473091d0dd68d392088323196432b8191173e2d2c1ba800d093e18bc4ba88cd150a2df40cd8b21014e2a3caf4848f1b462a6693e8ee0951f17bc35b92e517352336879912717322e6c2bf8b21047e159c2068fd11f8e3d0c1d788cc950b2d2c0cd849f09a21c9c8c781570f522a943d183291fe2290a53bd51121d52826a4587aa890b3fdc18c823b0909064632c86570c8e2d2c1ba800d093e197c4ba907510161e8c34482d71fe2290c40786fb0bd21aa431a862f0336064450d810f14120cbc8234a0991ee23d4268956f16f9064698b819109a2135c0a98b7d20162bd2233c6470c5e1dfc3d1846714121a221bac6590cae2d2c3178a77173e2c845428a4312ea029c1ba8aa5151e478c8598b990afe2e6c2b3823f1b5a42147a14a8f8426138c2708b6716fa10d437e4a858cae19645a58a77173e18bc59088f711ea191c31b82ad0cca2a9418f956f011e25d45be80a70bd60ef416e8dab09c62d9c24b9277022a1e043c2877b0eca1cbc3f88405055e1a2c0e683730abe15142ad8b9894ef196432b8a7716fa197c5a586370d5e2034404906321322a14552831f12ea17a459094fd014e054c188820d21b52a16aaf8b2094ef196432b8a770d5223d447b956f065d29de32c8657169629dc5be84370cbe2c842f383bd0d56202484c84bd02a648d40ab8aa494ef196432b8b4b0c5e542c55282ad14862c8432f92211f3a202c26f877f0f464c645b34a698632436252dc80d101644743d18a688fb316fc2b487d8934350fc3f847d98bf653cc3ec84510f46489249acb490ac62d3a2cccb530ad22d2a1f0c43902ae12f210ec21d07c109d6555919b14ee2a843278aab04ea173449a8a990b322ab432f9267101620443d187490d3e1a9432b831513420b8c7f594e30d0e3f8c19e8493150a157c0cc82390a22145c30984df083a175c54788e914b529a632f852c84eb2aac5548599155a29dc23e8a6914b64aa44d0827523362a82534c599155a2aa423e880d0f6a40fc53449358b322ab432f8a77093e24d455592a913424eec7f54a1b8336286a49ac19b14b629dc24f8a7709ae13fc3d288052a021666a968a8f126a2a1453b934f15321254555848f0b32296c845919f0c6a402c0b693008b3324d45428a77269e2a645348663086a2aac26b900f077210243d491990b3154b653b8935150a4d3c54c849509a2123c7e645998b322a829a7c935150a2aac53b9485151e481c8cd89a11542194c0db934314b617543318c8d264e2aa42af841d0bde18429a1c7bd268648f249ad52d09c624d49a7552d8cea29dc54c952d151e139493490b314b6109c55484d7081e3f02a96ca6914ee127c53b9525aba6429ca8bc7a52a0b13448c7550194d24294556501183364042a76c23f1e3953861718fe39fc6499aa68c0d504a14ffe0468166926b19dc8598935155229a499dc0a7047e36ac8428f40a56f0ec49ff524d9b56063472d513b85c61934343503f84863c72807c409201d38d60d682d095cb0d6c7d7489f835a076244dd1c90ac640fa36cc64d0e421e8c95b94e12499186e22589da889f0344128444b93ca186c227844b0646269a22cc43708b1112e227861b054e0bb44f2889b0abe095418a864b05ba1994191889f256e1c7c39287fd245e3254648844b0db1227e0da81b720fe2a9a44dc9e5064644ec42bd19b154d113e30d8315054e0bb44f28ab31406113c42b8255062a192c16e8c9519224cec71a871f0502114c7b54857886e10d45c3956b16e1113e12a82dd0cca003464a8c91089e552a30dc2a705da0b747a7831d14060a9c17682dd13ca186c44d89a710aa215caa189ef09aa3daa44dc2a705da0b7418e8f4e8c37192c4f2866529a2422c80d8a611136227c57b91f30a322b943498437063a186aa68d08b137553360a99594a30310e48c050bf893213f485f8684a6af173c9ab54cb81be1b5a4f2d0f1055a27944ab54c787761f3aa5bd07f2716155a55cc51d157140c634d9030a9631a6c5ca523d8c9e48f2832c64f20c9495613494b0a3a7171c92a50778766474a3f6c32302c20c4431b90770fd952ce2af85630aaa2e8aa4dc5cf0c25525609886d6a91b25744bd83771295522e3b2920ca1531714854548589c2521434f8e170c5e16b49a0548589c216842d3934128e318ec26350af89c642baa28c6732b9d509e20e83f707e64bcc1e1941526e54e7e20e95110c314d5e20e8616a69f138c33a8a10a3c310747af850d033a4782991c40707ed4a7627091e6a43b2d6c26a8ad896df01d45b74f25a30a3c927f4c6731fd2573a903c32515d12a7e3ba87a3153d0d461a894448ba31744ae050a986b6)) (q (ReplayFast.packedGroup 6 0xdcc31785ed0106195c5ab81910c8e2dc4331843508ca1f9c3bf877b0a8e1ea43f885cf217d1dd631786570322020c5ab856317461b4c2b48ba50bda196445d855f26e62c0431a8519224a17143ba90e28fcf125c33187768fb7032caee47759652073426a8b870f9a2acc34a821124562602369c5630ad22e945d185ed2965151e041808f0cae2c02047c08f0cae18bc5658a5f0a8e0034839894503361e9c57186d309ca123c55f8ee10e2f029c93e8da28da7251455f80a70d221b0e9f591ff015a359a348cedd24fa36822a3c5f10c2a2b649a08ae3157e247caaf408f8106195c3178b01159617c4047869115c6151c30a8ad924be285c55f8d872386460a2a3c65701062c040478691159641cc0068ae30c8e1b0c0cd85470e4d1b0e19491ab142d1a460418657160217c456586470c5e1a4483995e924be2b6450b92770ef61fc49174691a6822c02047c6350f9a020c32b8b010be2196431b862f222a0c7c87989450652185450b8ad9208e045455f808f014e350a30ac4e30d71151e0a9923481d303a484f44678ac61f6a216c5630a8d0efe11580bd044d0b967e2850b1dd1097653690f11439069685390c6832b574c0aac42d244103a68a88aea81070b940aa81950da6499c4049099247e054c3548083054e48ea041c155032a1b4c9338809213248fc21b84b5077e191c0c885190cbe1a4440587e701d2020c8c187752aca119c32b82731156252c36481a504ba1b0a172c19502aa119c369865724ce202484c918314d90656172819524cd0b9630a92670e2e195c17289648e2f225430ac5f308ce1b4c32f81910cae18bc5498aab14b6297a294c497086a3f7a172c80d20c6195c1078895047654720cac65703221b4c0ca800d05ca119ca5f895885cb202c3d1880d223a25f44b285692a8e343c4a2936112b9055623386d30322195c462815512b2064436988c50cae0554348851912fa492c2e3820f101a27cc59341558cbe055438b86aa82ab42dc369865f0322195c32386350c5e2034405911d0f9a3f740aa83cf09aa41944b28b810abe320c90e837f162d055632381910da6202c406911d1fba42dc31a87cd0f46418c32b815511be237417241558c8e06440ca86d31016203488e880921323f7485b87a3001a197c32b85c70a52157c86d83b7077a2afc2e7841d02aa185286dc1910b8e1b4c21b86910a32195c25e81532b2a08347ba87ce8c2b195c30a8b249fbb1e8c32f85631fb942de933865708ce064436988c50cbe191c31790b70abe158c91e50b790161e8c406911d1fbb171c2944aab88ce195c0ca86d3001a197c0c8862f26c229b454485e72442125c21a8fdf1016320c5554a5b94da4884406911d15d641942af923c92b32abc48089032ade2e0a462ca5b08f90b965c082e512c9225631a87cc8c2b18bc2f685cf083a4494aee861486ff17b4a8a8555039a0dfa3f7ca5d26c22a1a3e6c16112b25652233c31921e20bdc0ca86d3001a1aa40c886570c5e44143d18467065a436451a87cd145e125c68786670ac61fa46418a488f9b137c7ce44678d520bdc19784668e0718d4317932a88cf197c38b86d3220a119c31a86570322197c0ca86d3001a0c64355880920023fdc32f873b0d56203483181530f9a1c0c4b2821321b91c0e8059365099a2b64381895c8f9b2c5c9b28b108e2f195c7ba4703876e4a92233c497086a119a369d267101a418c38b42e58322171c32f82730c8e18bc2f4820f0d92436c0e680a5224a157c2bc857729121a1c34295550a561c0c09d82e5072e1b4a3d6d4bb16191c5e32b8955041e08ec2add211161906562ad8657032a13cc354863712aa231c462831f23e62c3404784ed0f99156e32f849f0ab6286a333c65f08fa4a04912455b832a13cc0c8865709ae0c7c2ad911509a2127c32f819b0d5e4aec405880f0f461b2c8a985030abe158c2038b81170617b485b455b8c6e18d48f78161112e22547ee831086ff0dcca3f4195832a1eb440587a326b60654878865714f50b36a6e84ee832b0dfc933880f0df6202c3d1880d0f6a1d940c886590cae29ec2ad82cd16a206542f68b530b322c342df8b58832b197c32b862f032a157c2ab8555039a0dcca3f8b0c832b17a432b8a230cbe191c343868505ae06540e687ef014e2c320cac6570c6e18bc2ae82d106e6043c58680a7080613ec0ca42cda4ce203440587a306fe195c51187c30d52064431b862f0cce47240e682d70599156e32b895486ff499c404909910161e8c32f81910cae18bc24f9153244a157c2b1923d0ab61c5c1bf84d1249d1c5e4bd85ed12f90dfe0c887a30cbe454c2b1855f093e195c31a862f0e2e561446485570aaa286c26b892503ae209c4ae894512ca0dfc8d347178cae25ea2adc62f0cae499c40581911012197c3d1849f244a454c2af8563247a191c34482d7101e1bec84c880d0eca418c27986a90c6e17a410987172ba6029c9068237039a156c2ab8a4917022bec16883c52535156e16b84f30d52195c31b862f0b5a156c5248b8105a24a6e08795692895156e16b865f0c6e18bc2f6855b0fd20dcc1688a1b0806043c27c81948e2f0644933880b0f46197c8a98563093e489432b8717164a17b459347178322499c40587a30cbe454c2b18657164a18bc32b92671016064432f87a3093e48948a9855f0ac6) (q (ReplayFast.packedGroup 6 0x2bc571809128b124160418193093e13cc32b85f10e3a259458b80a70336231405680c927d63afa462cd8d23fe356a3bac661190d117604183290c5623140c9849f09e6020c32c865708ba2414247895d0336029c54c891e88bb064c24f84f30106064432b862f22b6259454982130bd6029c0cd877515c6241c35b845d1706173c48f91a9210a185a48fcda323fe35a222ec49f08b9241e85992e517052416af484e50bde17c4482445d8ad21172482d2e511bf0fbc2ad48c5810618ac32b862f16222c5c27290b325ca2c9a315c1930106195c3158329093e22543d38a6c912b127ca92462b8326127ca928193093e195c8c8815302ae48d453645998ac620022add1e3155910b60ab83bd23321cdc3cb862a8327195c4aa819314f6084c21680830c5e156c5428b1316762cc40ab92a3161a45dc1de86f7097a0cdcac0455b8cae25540c98a7b0426064432c8b530b3216fc11f94e90faa1c442ad47bf847e177c9ac442d8cae2c342168657032629ec0c886350f7e2552403c319226e448c8a047bf96861a5410980a70bd61dd456587b123ce2cea3d8c19b0ded1eb62308499091e368434887c922f639440c48e8c8eeb14642e2896b1cd910b632b8b43032629ec2168b3b161a066c4aa86f782ae0ef480e86f921324004315c4bd0c5643ea216c6571686020c2728b0d091e2cc40cd84991dc21c5c4aa423d8cc60ddc2f1842c832722540c94231a6e64d5c10487748327195c59d81910b8e195c4aa8693032214643d640838106064c32b8b568437198c880420d8d2a28120c9c0830cae08f45c391570322064c5d285bf046214643238b290bba0ef410d87970dee08343e589810faa53a210dc5bf0a3244743da87cf0a56086c2fd423d8322195c0c98083174a08c411e800d20e62ca422ec5bf16b2103440387de847b11740c886570326020c5d285bf04624d845b88b291a1e17743fc87b50bf608f44c0445d8322195c0c98083174a2c043d98b288327064c11880830322195c31b8b0120ca1ec4853845d118a2e1ca7b95c302a61efc55948c58c6a1f340c98657010608c40c88b0120ca44743fc8d0f16e2191c147800d118a1c0e32c88bb2b961c0a462c1910106195c0c98b0106b6218e1978f8c88bb195c0418647032208c40c98b01051e0034832911d0ff2343c5b885b908ba450c5c3445d8326195c041819104622c0414bd0652ac21ec2147d065223a1fe424f84d722a6188c43141938462020c0c886570c8e18d40c985b9051e0a5c1ac8443120e241422e841b0842402c9e0816f02e647bc55985c7055a23142958a4f036a0a6c1748b7c91bb06a410c445d852e0d640c985b90fcd0a5e14b845d046206443239555118b101c839800d0f72201e3658cac88bb0a5c839800d051e064c2dc85af0b9e08c404181910cb2195c32386370c6a18bcaaa87b9223a1de43fc91530d1e188c33082d708ba2e8c07f900b07ee0fc445d8173100e157214bc28f0462020c0c886570c8e4d845b88d0f0ff24474aaa428f8106195c5c3828f03260a5c0068529a0e6549214bc1910b8e173c20e85af0cae020c30b823922ae08340c88519130217ac914428f8106195c59441938cae020c0c982970b9e196459486f70f2e1e543d1852909260a3c7f8816b284d0a3e32b808303262ca437b87970f2a1e8c2948b87051e0a5c32c863706222acc0ab8e93092610742e78453284e145c0ba8dba8def2e1caaf94fd299a2aca294d063223a195c0418647032208c43198631051e064c14b8b29120a241c20e85cf0c6e18bc68786850d1e2dc4330866505ae2e8c52785ed0b76185c294852b036a0a6c92a909501da0474188832f059d14a611c85912422260214bc00d20e62ca4a928b86832718cc11880830cae191c31a90310bae17b414b800d20e62ca45d189810cc2029c34287f10dee066c58d8192852f020c0c8865726c22ca42948ba2851f18cc04181910cae0a3c59482972062175c2f68ba3130223145cb93610a5314a45b848c58106195c05386610462064431b86350c5e454c3fc87f10f861bdc2a48731039a293c168810f13e1110e2e7841d11550a5e32b8083165208c40c88647170e110c3cb90a7223a1e94aaa83590532107414b4299801a41cca8242978cae020c59484430f2a1e8c14c829688872e1caaf831f15650a5e11880830cae191c6878685052e2dc214cc4931fe205e41f942978106195c482890705320a5c2e786370c6618c433086651746293c2f692550b764254221817307e522ae1e283f08fcf173c1f847758b9e578ca1347198b720fc2369cf310a4e3bc2201c0d1048d0b363318fb2846306442b185690abe020c32c86570c6a18cc3178ba5120a2d5c5d186d30bda449445d8775001a08c426b84d10a8e2e1c2e79031078a402c1fc91e7013a056c0d682cc86fb2acc1568a4e8463020c32b8b570eea41cc00681910ad22e942b18ba30bda157c1188b871652574c74390a70a8e1e942e78611080e468a118c0830cae2ca4041865716ae1dd4839800d0cb218bc0c886d311760dcc2b48ba50abe158c5d191250bda1f9c1be82310c22173c8ec8b008463020c32b8b5720e6064432c863304622d5c30985cf27a640f45808ccd09620d6c68c8f2d04423bf2118c407039a08e406c8429206208344c085eb014e100c38c82308fcf) (ReplayFast.packedGroup 6 0x16c41e5959a8caf10d4334862c8c2b084c908912f1fcd16fe04e83f88b3b147c28e85848b1f1734924422fa292073c897822e8a8f08140e245439b6a063469644cf9b0a3ae40c68e3883fb07f494844b981060a8c14f820323f5119671e818d1b1511766bd818d1c5d0abe2f19078847b477c25c42358d36553a118c2112931064e0418039006e0a820c8c575213a3c942ab408f89d21ae2041c08f032608c424b84350cc6020c0c886590cae191c317823d046a157c2b483ef0be2155c0e68fe911921dec38a87350f2a1fc4344922f1496497c4be8aaf0426055c7f384bd0666165483d4235847a195c0c982310cc6191c24b86850fe21dec3f990990ff21ed404784350106482c85d846506e60abc0a9818f02ae117432b8193011e08c424b84350106064432c862f099e08d45248a0b0be246f42ae831f262201dc0ec4235a4ea09d449c8aaf0be208fc11a445d943a49d453642afa9fa12f42c78b2729d2252a11ec08f032608c424b84350322195c8df823d157e133c2a1423d810618bc32382310326023c2f790b3047a125c21a86630cb24d5c9b9841d0412157c34287f10ef611941b982af0786505481d42af8bde4dcc9ab8209083a173c31791270c6618c42dd83f1282a0eb401180290b0a45d4194859c847b12cc23084e8811f08f4157845d032608c424b86630322195c323808f164a2afc2b1935f15d5023e0c98231092e198c04181910cae18bc2f8808f19aa2c9c542800d09ae1dda22ec1930462020c32b86350c5e151c2f895851152232439a845c8a8f08c40c980830c6a4a7400686570322198c59288ad1152158c8a987f320021176ab7900b2b0e29b2157c23d0cae2c5a11ec1930462195c22e82af001a151c0c9800d033608c40c98461091e125c77080830462064c0068461091e17bc3238191092e08f432b862f0b7e1ea4464871712f516fe11886470322064c24b823d0c6a403c2818543080e173c1e28a8b2015151e23084e912ca029c3d642af810611742f786470322064c1188497047a195c3178a851702320c38a8763055e2a142f787e31526259410985eb014e484411b8239039a4d5c2ae8ae306e646e222ec6470322064c1188497047a198c04186570c6a18bc2a3800d08ba15a43d985bf244a150c3fc929d0f6a53a44b2445d892e2e0c482845c8a8f191c0c881930462125c11e86630106195c31a862f190e2e0c480890308ba17c446487350f52403c2a1900b2ade054c7fb8aae846b17ac8318765046a48c40e683732901150e32b854715f5133e2f18fde855f195c0c98231086a198c24b84610322191c3178b1712ca28d487092770bd60b743c2877b1fbe1cbc3f88b81055e54e4345445d974208f459342318326133c15682f70c2a41cc006823108ba020c32b862f0656066c39844cf88ba150c32b808304621854505819320e600340cd86d30eea133c51a47758cae064c22e8615001a41cc2a1819b131e2872398c6bd0da72874272898f1469150e0c98615001a1b4c2a146158f7e020c11884e31626150c22e81910cb2195c32391e30c2a1fa45d083ef2912475c39846158cae1174041823109c6478c3ed8659162615fc31786b90b5a150c0c981910c8e18d42b487d90eea1ecc462929d146a0b7430a47d98ad216fca7486150fae0b7484c918314391efe118808308ba064c0c886590cae18bc2718b130d72478c2eb87bf0fb645ac3ec47db8cc2199452447bfa3c6237a381c5eb014e51f237ec32b224d1b4e9ad82dd0ffa1d2411d95be8463195c22e929f145e150c04181910cb2191c31782dd0c2a2db4118855f0ac62daca2891251176461411d86d303f6414401281252a22091c3ed94eb01aa18ae6c18e37031a3ada118c6570106064c22e8a2f05ba150c3238191253e18545b685ef0cb252243fc87fd223a1d248328ad904760b74adf8231001918562df85690f7d150e32b854312ba020c2f78193162657a400690730326195c4a5952512c9150e2a1865712f9156e30a8a2e8a8706442b485f308ba064c04186590cae25742a184e30ab518561568a888a87003483989250cca321c4a5445d8a86020c31583290326117400681910cae18bc30a86fd0e062d6c5b589058be24d02381c0830322195c2718b1323c62e842b487028dfb146437e84e31626478c5d0897b04ea16fc216461596222c942f886148a87020c31583290326117400681910cb2195c2a186610ac624144838b1112962c4c2f2857f164e08fc3ec8fd4920f1bf42718b130ab51bf621b8a8912ba084c37e49058326117400681910ac6150c041862b0652195c31a862f0eea1c0c5ad929d150a2b643d98b6c8e07020c31781910cb2195c31a8b130c2a15fc2d68703118a4a745c18965152616fc11f94e90426421c90848c595c62514053897513e91c0e0418b130326064432b83cf06b61ecc7d7870317051dd604181930322196432b863516222c5c589929d0e0615fc5728abe885b1a54216462b8106064c22e800d0c5e1af427084e3224e064428c865712ba2d6c5b68b110d2616fca5d445d8326195c279849f0c5611743ba848f12ba066c5888ebf014e49f44624775920a020c0c9849f0322195c4839253162e2e043ba8b82920f24140418193093e13cc0c886570c6618c42f7871d12ca2c5c5c0819b014e198446290ad142a)))) (q (q (ReplayFast.packedGroup 6 0x28e65a949101452f7628e852318c64a646294bd7840e093a5cdc20b21812e5628e851f0ad2159c4774b2580923bf2590c39b0826440c25040a3996a14742909415196a2e540514a8b818202ec5da441588c611d2051c0a30332145c20a4419a4760cb220ac41505ae028c9c88418917701140218c5a9137361465d44198a3a147c0069483167e2cf4324889a882b105420c8bd68da304dc64444198da232d42d8851d0b46148445d841902de2a2a45dc18b01451b460518b9b1af632d42d8851d0b46148c64f93b507ee3cec98688bb00c601dc0e28bd7007e062c5ee86d1184e30745f646d19642190431982a10b4632d464f8f3b0076423c06e85b107ee028c5cd81730d421b448178b2497bb311c0b9939a97af2f945ef868317ad2e6e0618bdc8da3147c29186d118a6416463f4b2597962fec5fe83fd13912c86017803117e1105620a8cb4961300344e84a99999e4eac65f48a5810a02340c24419984a30a43418c208147028c20c479d8416410a20cc41919691d5e2d5851d0b46147c2bf8c870c2d10665f38415a58e2a62051ccb50b62190428e85a30a46148431980a3082a4c341b79415292201dc1d4879d08321d5c0bc81c505464e8c9ca479d973632d22b2ccc707fa32fa2b0c50725f1105628f9055186e0ff47f340a3996a14740518415117630da20accb5172a32d428e8521282a1d5c45285b10c7e147428f8fdf197e2fec64b8c9f079e05ac58d84cd16422c94017839d017200fc2b08565082a04a409a8c11197232f4283879c914b147445d8cb689b71b84a1740a3996a136c7f38b9501461d5e0ba8c9681471d5c5ca8cc707260dcc6548bfd0c82147c2918633014641646ad88a5190a2b9462682a104f62712452c51f114a2ff401d87d30756330c8238b088147331c01f80a318de4ec40fa903b2922330c09a9047203a1b5c60980dd2875411e2298cc4a07752446428cc70d06330a80ec1292995403e09f81a09a33147428f8d189fcf2e5461c4d198c1e462a66ac2bb19a9136e26d8c3d09b6346465a4d859996118c60a4d19880e346464b4b9b97364c3268cc6410a3a148c3198b1b02f205d464e8c012572147429181c91a32314226dc407071e02e401f8cb50b46136c6218c9702d605d45f68c9f1e7630749864d1984fa272260ec03b0a3a148c290806300ee0eb41d5802b038a30a461280dd183a04d422981f10dad325e2d8851d0b46148454544db89b613d431f85b102a6133428e8523192e2c5458b8d85137e07240db9491189d325e26d84f509e616c420385a309a2327c1fb8b0d0c7e16c40a984cd01462c6c64b4c9f8a3a14841b74c979b0e30ec61f879d88e613a226dc51d0a4234640a9838f017216cc32085a30c66104c3b4879d192e0c5418886a109b6055c5364c978172020420987690dba026c0c7876b0dd2054c20385b30c8252447f383111866327c5dc8c0f192e326c19780cf027e06841ae84e327ee2fe27f3c5b10a3a168c2908a8b02f230ec1ae817b17dd3f7e28e88ba90bb0aa442e4fdd827e4992571cae302ae297a7d9c6390c7e0124026848c9cdb16c42d186331cd92e4e5c98b5109a22e02736c17502ee0fe47364f2d808e487a792c149075e12ba77ec0eb211d3a4e07593ce9cdb1a8488a46d38a3e14843694e57967e158c59e4e39808607ac3684dbb816a03045ea4a4b83fe292a6c3cd870312062c5e64db58a3e148c0fd81dc9b0f30240c78bd086fb0df45ab4bf397e6300a6c2c51d0a424aa41b74d5b9ab632da696cd2d186d35ee6bd839f073a330a6bdd295199d356e663854518b934b66168545188134661e7836e99ab147c291938e996332c42938c4a97772eec5e08455175128964f28a24999b337c65a852718a932ce5a98c40968b2d146384b7d8b6619045be4a65a3a62994a4b4cad8766321a63cc5ab0b46184c30b8c791927082c5254c8784121672603c5a30c661a7a10fcc2f043e30ca54cca9926192f3e6038bcf031a306a635c3b30b3930d60fd909a97eb0c645594ba583fe076a5d0c50b26412e5e2d185ab0c252e561d4930c9707066c1a24b7da8a60c425acc51f0a4641649614b53986a30aa2dfc5b10b4616fa41fc5230a4220fa5a2cbf508aa31aa58dc5a30c6605e43504aeb98aa324c13d8c04907f20fc8664ae58a3a148c94c4aad99260cd462142f98422095c19c82f922b12aae628852719652a662d8851d0b4614841d48a8b87ee0dba52dd3eb075e10ba525c3b10b3929262d485af0c25285e04189152465281627186bc8a2b161c83b83b10a2927d60068b4493e703547ab49f1875e444c258497b9dca3f3427d8fc2916f003445b497589f213dc7df496b8476090c41149598cbe13443259073034a4dd248fd0730d11241e31786350f7d2416073842a91bf369c72b818d1dc923167e28fb907fa36aa254c06300be12a243bc66120c11f7602f801b00c221f48cd920710ee071441982f50fb706dc1718ef48fb317c433995848f3f017c03184ac89b3114c04d879f09b11efe024804d09211ece026843f0d3619145ca8521211e01ac1c147ad88c6396a3d4c3371ee51e1607592188eef0134a15477589ae42a23b1c14124c91b3e3ee86cf294108be2f2822e8e6319a486a472f85da3d4a38bc18b1b1d1b4e1d183848d17157c40042af8cda0aba32cc0830d36) (ReplayFast.packedGroup 6 0x422c40b4bbd904e0c8c40c88152472204a5ddc03b1e5d2ede2ed9090976b010480e4bb3878a4efa0c9c2d703252ec62ea803500760f141fc4ba7909a15a44274b65808247125accff5200e42925a2c2dd067915062e58540965b14648884b2b831e387a0e4c1c929592a2e0cd8eb6922b3a6413e8eae90f70b74171882e90eb398c93d8e1490bf3b2caab8dc68f9704dc6ee47b385c6377a3c3c67525551d561bb906a8e0f21d410f887a8deb217c10f88648327097c0c946d38a321f2c38391588ba319f4041825f04690fd61ad8ffa843f19542e841d1864a0726041825f12290426a1783fd2ae901561d0936e80a703341d193c50705002e04280a30c7e190428e85230c66002c0298c0902ea05ac0bc8c1517d603f4607845707ea2f3405b8055181a306494c8c0b204a149c9d7405580a602e405b8c13183a3032029c00b010a02c4029817500aa30e405c928517a10156042800b00a60154291851d2532028c1ac8175183a32cc0bd85a30c661a8428f8c35184234b45cc40558016014c042817502f614742918c2f016e2f441fa81090392087c615405380160214051805302d605cc5f78c3d08ae015461780b7258e2f4202ac08518662fbc05183590c821474291863325321bd461582a30eaa2f42029c00b010a18fc32080fd07ea1ecc31f864101fa0154005803500a602c42d8851d0a4618cc0bc8b1b099a074405c80b70da6142c1d787872532307454590251656063c6134b2b81460d6428f8b93222a0f3c2df908f009a2fcc02680a301be115c9878841193209f46254787831e307a0e8c63f0b6213340518b1b07ea014c28e852317962f8406f845703a24a645ea93b10a1644541e7930f17c5074605183f517c2115c0bc8bd916361904319902516562f4a02ac00b0146190428e85230c66015494c86f50f0e2d140bc8b1b204a07445ef8bcb17b22f4c22a8b2b84fa27620e8c6410016015437a8787168a05e431985230a3a4a648128b1b014602e43698c1d03a2333c5ff8c4f1936332c293827d272d1b4e0c78c2283a3148c28e929901462cb43698c1d03a230045f893a51806114459541d181460d6428e845503a232fc64c8c4b19624eba0e8c46303a12d1604287b39b0e306a3c3c5230a3a4a6405183590c660214320816b02e630ec5f78c2b17a230cc15184550eab09f405c89d31872307465946f5801602c431f864107ea46c407e40558c7e18cc00580850c82168c02a8c2f18762fbc05b80c517a230e461083f5165a30dc07e846302e61a840e84055801618fc320816b163603f41fa80550dea2f7c23187548deb118405c80b718de31c4369846318d9015637a8755017202dc6378b2d00a91d565ea8bdb17664ec237ac63f0c720dcc2468055016e2f2c0e88bde87eb00d429185211e5907460518455166101560518359168a2cc2005c7b3017a1e1c5ac8b2d0da6002c6368c0d18e2118c05183590b62168c1fc8bad18e5002e5ac8787165a1b4c1fa80850162028c1ac851d0a3e30745d3800b054e36d48118c09187631046968c3708c62d945728b52801730d45d38b59183a1e1c59686d307ea0214029805700aa02c40518bb1204630ec6168d2d186e0d24231837b0dea1d5400581d097632e9c1fa80850162408c6044ba796b21e1c60e9394965b18e431f8b2d09192d663c383f50f6602f405f80850162028c32086331872304c6378cc3186a31748118c8516b20aa40d0814517fa2b941508455189a09ec4c2478781620fd497c808518850fd63d9808507ea1e1c2858505187d1e1e05f8cc887eb1ecc05f86390c7e0fd42468c2119910fd63d980bd010a028c5d383f517622ed43c38c090a12305c5d68c14976b028c28f8c3b18e2142460e8c35182e332c62f83dd15a92ec60518359175f16c42d183f88f0f13cc05e808500a6015c051851d0a3e2ebc6178c37183a30d41a484631a5a0dec56a8b650ea60d6c3c384a0975f028c2848c17175a336a1facba70f6602fc05183590b62168c1fa8c13196e330c2318cc3014633145d6c3dd08a22b025d3c51f0a420e223d9cbab0f662f140428baf016214245df80b9174e46c45d88bac97671b4c596c3a327311ece5968bbd0a3e14841c48b2d177a2eac0428baf01460d6431c85b10c82168c3198bb1175a05b41fc8bc30d4244540ad815f0f652ec6058818f015a2e9a596cbe701460d245d58085175e014c1ac8bc5165a2efc0628bb5186a2ecc5d88c5b09e6141c5e18bbb17820f5c231855297632ea45d580a306b21904319814b029a2b945db8b5917762ec4150827b2759316e0428c5b175d2cb65e28085175e318c5d38be700a602c42848b2d079e4be45d58ba901be028c1ac8bbb261d2cb62848bab06e6028c1ac86390c7e516c82083b117762f042468bc708c62cb2631cbc5010a2ebc05880b9016e2efc5da8509034230745e3814b029a2edc3418bc097cf2eac0428baf17ce118c5e28bc10a0e02145d7814518b702c40d04be781460d245f38bbf178a02145d7814500a602c40518bc328ae452c5e04be7810a2ebc058814528522f12042c085017602d45d391a92751021605a808517cd2a2e0258db521fa2d62042c08521922a2a610c51f0a42513a60ec3b11a310de61a48378951736ec9638a8a97c72f6c9698be2982349c4a004bfb871e42f25f6c3932179)) (q (ReplayFast.packedGroup 6 0x3c3bb4ba7801e550a1b2c00f06c925a60078968969b003cacf4b45801e55ba587c00f1c612a7600794d29517003c80f4a3d801e52d20b2c00f02c928860079112942f003c8834265801e0992502c00f21f925ae00791f292b3003c80c4901801e425a47dc00f244d23e6007916691eb003c8b448f1801e3f8246cc00f2125232e007910a8fa7003c3e9426f801e09ba460c00f212922de007908e9163003c816402b801e00aa03cc00f00f110560978414868322c41a08f3707b23cba1a0c3dd068122c66848d0707ae3412454c23b127d228e68a82211df1221e2f7833090ff02541e647ff801e2df43ff42d58d320b5243dc1a72532488c2e5947690f3003c1d790e690e313cc4ac41918bda064240bc045102d16260a5858890db098450b42f986320be22c8c5c52b1d08762c8821c8c9f1a4c8cc41638126058a22fc64f08bd11a62f184688ebb17143ae482b863620aa434c5c529e121960419026800f04a40034379871a0de23c3c4e50f0d216633a8a0490ab020cae84851810647da3ffc0830ffd213e041931c909b020c999429d81060a72151c08305450a7e041829e8cb7020c32d484981064b62318c6310c6618d43178286908b1a4c914483d8b9e509a41bc64d227120d604190249063095c9ce482f8c922c3a415c6511539209e3268c8c8beb1a4c2fa48239d823c9a410c423251d207e01993e68023003c1d982092215001e06f810280070f6400386df0136000c0048010903b03dc9c6481b81064f4240cc2bb232d205e0618bfa80cf066c0334815831634fa409c6792b091f7e23e915126491f6e47084d1118d1ec602f804d0092018c317863518d11cd622b80df02524c3a38dc62f0c6a1232383ccfd1daa0f6476546fd80be01740d046f589ea3b5a0b1c00f042a058a160c2c10c890a8604182a08da711cc9024589a516068229fc2b705d90ffe0a080f725aa047c091848307f50f5687487de87a715e48a343c7801e4ada1b0cd131a4a1a0c68f430186920e341b042db85c6041a167c14929250a3e28384b0843f0b2c92282ce84370e541ce8fa0832717743da876508160ffa035c5c326a901a65a686cf12ad019e18c8a2080cb095416d81c880733b1419c8f52806f4164168403580460f1c79d928707f1004e2bb8610802300cc1ec8395148d003e00880131152003c03280ab104e44a438d4013802208ec4134011a252004c4b58011006a00e400acf231a160894778401398fa0046192801507aa0c8c18a819300ce01ac258886d002601a403382f50022003c0b3870710260b8c3694013802601a40ed80370cee019c17a80111762252409082d10c6e094c32180e70d3e169c266821102a60c0439a87a3051e064c10f881f04362072147c193043e22dc10d884d28be23c210dc64907a61f6c10d828f1161005601b85f1064601a403382f5062a064c10f806500d6068437a80152bd214fc2c487b1103a1bf440f8813104615a4401c2e31edd005601b821f002a01ac29f838123791bd60338065034201a417a88710dea20c23edc21b110d14fe01b85f1064601a403382f5062a0044007853f2bd2059c3d88813102a206c1718eb08f630044007816700ca02ac3838831236a21a2383c06700ca064c0d0800f01561bf442488d911460b8c0ab80a71a8d1bf637e925b0f62404c41b873f1ff11bf642286f585c62a2a29fc5cd00ca064c01b83d523c617c433b801500d613a41c08bb10aba10a4aee861687ab0c8c01b821f002601a403581d907aa19cca9a86fd0b110f56191806900ce0bd418a8037043e01ac2c283d50b9a17bc309823910f61b4c29f87071062216413a8563227914fe43d853f290e20ba369c06b043e01a42c2881f1042158c7b7453fa66a4522117c213045d0f56034832300ce0bd40c9806b096221b443d88cb103220f4a2f88c0839319449204037806e087c47c853f07aa06dc0e4453f806e087c47c882b064a0c8c42a86cf10fd0f5601b882b047644a401c8eed063a07260e48854855f073c15743d38ad2158c47d41d18b9a17bc3094193843e019c01c8069240e0bd40c9881f0fb6204a0c9d12900d2019c90382f5043e064c42682e304763c6a0c9d129240e087c034806b0326192411d81d10b122e9c7a141d1a40e00dc42a9485108a453441e81d11069064e894819283a3135451e41938072451201dc5c70da500de01d81d103262efc01b419383a2064c01d88170b1a0f4c42741d18076087c40b94bf03a21c1c2c683d31099074640b94bf0076087c878945f0dea074442643d38642072201bc65f0326205c01b803510f2213c12b822920ea0c54404900121f6054c0c2403b8326240440b823f0cbe064c48088170bd252fc2c6907511ea214440680830f6a00e401d95c10a7e16f4a60434187b63caa114c257152d064e40b823b177a197c83a88110e9208a442881c9062a2d14401819310c908a65de821f04522efc4264229902e197c83a880d20c62ef411d820f04520c540e49211106d08a640b865f20ea203428c85c71fde1734107823b10221d243868bbd225200dc01a8341045206640c383b7006a00ec1fc8bc507aa0f4c5dd4bc5864a20d25dfc32503912ef62c6881690db01a403382f5006e00ec41887b310d9205e40b81c9104e0c9440bc813063a209c10f881f00762ef440c8f7706b6) (q (ReplayFast.packedGroup 6 0x33f62f98cfd091e376c283844f02fd33f62f98431091e141c6f28ddb0be605fc9638dcd076633f40a18d329b9b36a46b28dcd0bee45b2257c50725d910c61d78505086212ba6f8cdf90bee37c26aec18b1b21352e7e18f3f0bee3f5269ccd5d1a96062c0c48d389c0f3cfc6ea84571e6137368b88bf09aa74b1c699cd531a6635540c68e0a90eb21d40bf4d659b522fc40c58d9c9aaf010c6748d0b1e623c6c73981e9191134ce0c581891a85306e60d8d57031606246994d579aae063c7074d199c3635840c78e68981b346479c474b8e9639ca40acdcd181a20546b24da9a0563ab265accb51b51021e04380a09c0b0cac10c82691c6938062d185b107e12f9e14f8be7053503f6320863f01f937ee132829e99e301046784ddb80ee376a6f2c07100da12b26f1c3b30b0e376e03984ac9b9f536ca0c4dcd981a381a6e0cb890b0212b26dfd4af1bb1208e4118f5090eb4b1c43a40cb8412032a6a0c2c503b934ae945884d29f52bc62b4856715e11a3e6a08d2a8d1b0e941c3436b87560daa30ec68d0c3a1a3a048c091015d0a4e138829302cd36f6ae285fc922b24546de8dbf04ee37026b7cdcd1ade379413d8ef69b9b35bc13c82771b9d2e662b38569173135be7798ddb04fa3d1a01fc045008600fc6b748b7804222da674c02f006600b46744cf1808a33c26d8c1f303da3732695cd2b1b6204b46df4ddd8be614ec20691f09bb3008ca8d4dd3860a19126a2cd451d55086e1c7821a916f00940b347198b521c6210fc677043d03f607e88b69b6f371c6e98db71bb1371e96d8dc69a97352c0c68e00995303046544d059a0a32a26e4c1891cf9371e6d781069a8304c46a04d459a8a38aa682c0c51a0936ee376873d09b9291e01986d50dbe0f749f68009148d36e6a30802a9b6f0ccc6f14db3809607ec03c4daf9b5e388c13e8e2e922b245413c827b1d3536be13c827b1c493616064900e9af749947394d079d5a35e40c68e2c8e973ab40c48e2c8ad73644762818d1c85000e1ec940700061b7c2b5874b06c5317662e8d068f9730b43e54d3f818634fa3a8c3950ea134ae099813102523842065c0470195349e14980a098bb31740c581891a4d31766d8818f1a5521d643a8c5c9aef3ab479183351e35359e6b38fc707263ec26b3c39d071e3eea6adc201040e0a6a6a9ce711ad2063c7104d499656341a6a2c18d1aed34be6ce818d1c9d32ce6e48cb31a5d350609b812b1b65031e02380c700f134fe05a8d9c99534a5c9468d748c03080410382a08b6b0ea42da45ff833a067c03c458b8c02162c2ff45b581a632a22d2c5a50b6a0fda68dc2391a3534de71b8d299cee063c6c14d219d163b640c48e4e9a37458c19b83331d6d34667b183391db1341e6948db9031a36ba682c0b71ac133f62c387d900f10e8602683a100f133ee0c68e0499e300fc69d4ccb81be045a20ac041082932f672e818d1b5932d60c68e58996706346db4cb1831a33c2654c2932869327e29185a30c82488c1504bed808a2fb264cc4810249325e0a69408991b0f5c9eb4c89872a445a643c39506921d42642c2c5023d0b0682d8083058131fe78581e71e3531c61f680a098df16ec26194a698db4bbc1804c6983ee564a5a6c267169921c621b887098c70eec8994c5d9bfe398c0c68d4890eb21d40c581891a6d0b0623682c09657316c59581891a81316e7378b2b1acd313609986d6975b0f742288bad022a283261fcc3f189a34841eb8d1a989b0f641ed8faa989735e4739818f1c5930fe7d28d1d07ba3f0a61ccd7907fa3cca61bcd3107fa37ba619c1ef03e63bc2451c3950005005600a917f11452b7697b8f38900f0b7440345938b262b72617c439239e46023b4c0830a3e19ec99843c78296035c1e3428981060a22000c3d7072a02fc209876b0ed21d2c36e800127d930b609a8139027636fa615c0c9278a0e02613c0d90c1e0ec42154c238a6e40f260fc3fb26e12f368c281ff17992cae0c58b2a9837351472f818d1bf5305e012801f043130360878d65031206346a84c0b9d8e0f7467d40cb819601e2604ceb71ece13ec7b14bfd8a6e4cfa5fdc5db202d13fe3d284fe97e7012c0ff80788d67029c3594bf19ce63a2c2fb8e9680d3276c0348a7c945738240c68d528cd7179c355908d213e19ac5154bef81060984190944c97d7197c89d4be784c607125f1d2eb24dd1f9605780ad004201bc0ec465987921962394c1150fca1ca49314a339fd628cc937491f8c96247a295c6490f421e8c2958687036a0b5c14e4be1a0e61c9a5efc6a30d4a18dc93c43d18bb6084412183190d5a0a9496087d507a1195e32982570cad10c603a843097b740f45ea902097b3081410582a0965b095c5964bd58aea14e25e9c34f06d92f4626680f102192f365df829d04c607625e5c0df276d2f1601680bd21792a0605f94008b2716542c98a808ea3501c1ec875085fb0844921873705f9250e121823b12852efe12f829c890f080414e42a58422176c12182a5299d015602a93d92b96121a4efc1f92ae5257e08582a08113022405041d583aa15e44ef4831841207ec89242f98ca206dc17c88310e3f257c38f4bbd8d26531a287cb6f0a1d2eee21291b68fff0c7c3ff4b258dd6001a007c00f16492ec6007945296fb003c5be483f801e20fa4f8c00f13e1196600786588eef) (ReplayFast.packedGroup 6 0x50c2c3947b0821161e2998143225514ce8ff8cb5076619fc2998a5b0be64faca3d80730292053c2c38d53181a05fcaf991150d3610fc4a48161236215ac31582e3065a1da46ee4cb594b634849f58d568cff14cc52d85f3233619fc19295ad19c205cc9568cb499c334840b88df12336572c6a583250646338461f8457158a26aca4e8a508a6747fc2f98d490766296c9f5947b0cfe01cc0a485870cf214cc6a9c1731aa514ce97985a502fe14cc8d88e1e9a93296c6a493eb07e60eac258814902fe355e8d88e249a9305cc6904ca999520fca6a2c1f51f8d296e2f98a5a914720fc88a409d817e228a01ac09d006904261c7810897af48045eb47cb82621f2a595c153165534f606a93629a1b170ca7443d18b820f422a5c66d0a95332e0948cca92db0f0c4b64d09827e43aa28ac20b0a2924168cf890486ff19e41bf48458bd62112084c0bf021133e67508e27031a35c267bc32f0ad51f6e3ed88ec99e318bcafe403980723ca2674ccf704423a72670cfaf1c2a3cc265acda917e2062c8364c11817e3042654d19b0756383cae547079cb63a540c78daa88cb11943834c0b9a1a0f6c1ee8f5488cb11946054bd7a30a0784131829c95bb080435e4abba11217f235ecbe7039501ae0da806a8d1f4654774426f9dca086e68083dd1d9d000669e848f00020524137821b02ea3e9a10dc48f04de00040a48fa70002052425683ab0be609bc8f18de328da123c346816927ee13cc93e8d4b1a3a2fc403f821a883f1a3c68442459c163b9202dca6d062e2722000c05b028651b4000826f00b6050c90286770d72524ca77400180b6050ca36826f0d7a016ca6c8001003e033c050405ba5f62b741d7826f0002016c20f91e30be61a34963842b1a8a0f3c6f183eb048a3ba40fa80c115752b76137800100b6478c2f9851325fa4b1c7124abb957605cc6c48ee8957720546a48b2b18b634e40988e8508ae207a02dc001019e17cc02d8bd70002033c13791e30be6016c83b92f90a1610467e292e71e81016e2f98dc10002033c0a6816b25f213cc285826f23c617cc6f18001258e09bc8f1868d1be2352c7e2805b08ae12b41d58faf0bee3cc202dcdf11f8a2fc40708f4100b617dc0f98f6e80b700bc6788d671aae3f1402d84110dad1afe0b98d7680b7231402d844f817203146bc441fa02a034c2894001883e050c56e8000883f34f4227826f0002123c0bf8513083e46c47f98d451cca3602227c001029a4fbc2274245996a3b9a000cd3d0be600041d78de50855000612287c904de478c2f98de3000209146f291b11a411af6289848e848b000413791e30be61a3435e814327ba4814a4993f3056e33a4162803f1bc636a46f88131048a359235ec26f23c617cc6f18e25000317cc6e0927d27de17cc13791e31bc647f40a684ad07560b0c2798d4b1be234747e28c3f118a000455d85671f5d02f605e80bf1e71104e20986bc886319dc19544138d7e18f492e42719b9a3c3a10dce091a3a33841ed809b0dc61dbc10d88c5082508ce897823284df09c4137816f086209bc0a48add895a51b472c4719875e0fca347cf21044a3bba218c27127ca09bc0a48de5236217cc2188169095a0ecc6ed8e2e8a6b17cc127446587b60f5c67c43e788ca3af2137ce23258e17cc1388e35076612bc71193e50d32123c3cf8ddb1bca50446f184e10a0a167492b90f30be219cc0b98e31079e174c128826f07ce0fc481b8ca90d1e2b7429a87191b0e346c7034d879b8e36dc6ea8def1b62207a38cc1af1b0e30cc31545359dca372c7108ed30e6a3b3a1f3c3e7238240d42ae426f8ba64b5c29a871907e24b7c637835504de1912718cde504e2021c7114d878dd650b46c34e2b9bca0282711c2711c56388c13885f31c6a0ecc6f184af21e6061c1818e5d1bc619cc2f8851f0d320fcc29991c11c6114ce1f985d30a665694a534e5d8a0a123a72cc3ab07e538d613893e5091e376c6f285070a0a38be2f98e34997b32f47754e2384e217cc717848f09c237649fc8e2323363964718c3b328c9388e247850704e238bc2f984310d32388c35a8e5d07661d5c718808325be34bc426832a9cbb09c472cc48f0be610c46f291b11bb6141c9f28e3584a23892718c327030d388e2478e2304e138be247850704e2061c1818e239c4638ae6f291b09c47141c71182709ba71ad46e94e259b5232f468385f719f9388e9f2856a9c3f0c0c2b54e1b816a02ec6734dcd8552392a6c3cd97031a3922697c4c12a4d338605f80c50172338267ecd2f1db109c667e848f0a0e141413893f7029212b41d58d5307e50d3e1a78448889f524c1f9427199fa123c28385051b0e4b1c6ed85f3089e027c6a993cf028609c41d98dcc9c2b17dc7d243e7a9220f9a707c3f30baa466c1fb83c306d9361e247850702fd355e09481331c6d09166ab82450672344c7ad8c891ced355e6ab8f06979f361c5e74d4f9cba38b42fb8e4e9a0b16849534ca99952341269ec5f31b8134669039423021933ee68c8d3d031633ea69ecd4f031234f2705c3371f091ade35b85ba9c133674745818f1c9d35de68d8d769a4336a45f881891a421d2c2fb8e5c99fb17cc7048cfd02922e242564df99bf23b12704ccfd0292503c24785070be610c46e68d259bca02b268ecd0b1a4a17dc68e4df9a37639fa6f8cdf11ba9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12428e851f11a623cc47e856315311bfe05180331886337c6328aeb010a2fdc1cc86ff1c712d1e06c83af140927ee6338c5703e63162146c20b0519025e04b8ab8926b0cbc65540978a3a147c5a380968b670a8c4fd40978a3a147c49a400f8b6216cc0079085012d225e7d9804d0092028c28e88cf111a225c44d4c0587ae33225fcc0a30a3a30149cb8bf8977311446694bad8146326c6078bb9175a327220ac45108292ffe5ff80a2980b028c6248527194127ee2d186330d42028c1ac851d194a301462a8ccd04fa27ea57ec3d715f92fde098813717ed22ee61a88ba98cf07a40f38c669c6b336427b8cce9863018c02e842897ff114422b8bfe919f028c28e888911660d6c4674bb39766028a368cc310da230ea708d3b5277111a659d8b0d16a211a45984d59840a0a72618c13b027230c26a3c00d1cad2f6e041804b17b6099414e48d18a8a2342472d0731c69238e471856311c9167603180610b3907fe0ff82d095cf17bc65c4a8f8bde173c50a8d468c0b1814547449f95ce29ea24ac495093d31fe7318c7e8d6f1a7418386b69a8f02442dd4d359a8e34d46ac818f1c2134d60c581891a692e3e5c780e699f7205469c83d719f5117622e8eae9d733e147c184f51efd3ac6ac8869e99731864982861697670e341cb8cb884b7096c5d9441188220002755c4e928aa13b274ec67d05a13a6e81983828d13197c9a2868883c307847df4bed83d62fb2550d4d700ee2a820f0c5f71fa107660f081d887a716a489841e187a607825d2c55117493a6627b93a69bcf04ec0998de6930b0b8c4c2490985c6242274bc0df16c930b62fb84168f971f2c6168e9683bf07840ef802100de02aa74bceb3026604dc6e24923926e254c156892292e3159c2b489709bbb090cabd453b9bba14ea4c2c2dd13093a462478ee09c773e042318e3a930f0b744c34ddd89e6377491b4e7d836e171c1154b738bce2dca73dce7b2305397e33785e51cf928ce0a98a329b7b197c171825712824ba2280c40f0a011d5633687548a0336f428044ff834a13fa4c4c9cf13360ab44c44495892a397a745c65105c6372a41bc2e3106d258e4b18913104e25823d7c5670f5d0e1601483849d0b0b8c16e89889cfb073c12a82d90555089e11d820f044d0fde20e85cf07ed39ee3cc880f214939c68ce8aa69bef3f4c6fb84571f592e6699c85fd01320edc991455b8ab62cc2150c25f05410fbe5cc83ee9a1b2b041568a0e95cf43c451146538d2a095c32992a08f5f2b9c3d78d0c832717040c946db886a1b6a737ce6907e11c16382861684db085413681b29cd3169c2d686109ccf17dc7dd4cff99fe3b0a24fc49f1605399688d85cd0491398e0f481f31e0d398670d80b31ad102de0f980b718992de60418e0316f134be24f93688d7b03ec69742858d7a0a140e542cb84060b2a72fc4991605397610181c29cb338c426b93689c6312647184e35893229ba718c49f158138be24f84991399389e14882f49c4b15f42bd807899cb339475f4e2387524792710c0d72045225e46384d7112d37fe12f829e9b934b74011941a99ff33fc6e48dfe9acf359c75c47a98f523ca26c6cf87066e3d0267fc1891c81339673d818b1b1932c667f8cb119c9363e6c78e41031a3b0a70fc0ed005538661b8836f00ee4f2a6f9c4571be538560fb92e29c1710e41de92029c13037ca4a4e0381064cc26fec0d3010d37be24f84991299378e1d483a306ad37360dd829c9b97197c9a28686996b192434349b58ac626d2275ccdb19a613dc62144e789ce13ac65a8dcb20361a8c00690df010627444138b3c9b9717344fa800d26ee27442c68950996b406c3518083001a29cc4e886f5a94a2cf2275ccb509d513ee37a84fa996b25ac65a4b2d8d2a2cb25acc4d7093e2d62275c4eb1b0d371e7618f9509ee3e626e0c10d11e132d6277832f196936c69dd868892f70c6453d497592ea25ea6c3cd871fa5139e273896b1b6237040068a729b830c64277832f1ee136c66d891a089f713ec7714db98842106c03c4db780ea42e227dcfc109f63f226d8c4ef1b0d36a67cb84f71d89359ea7a83331d4925d64ba8ee109ea3b6237acd670dea3b726b3c4f709f23ef2273cd6709ce3f4a6d2c0d30111359e6b38ce09b0f3ba427b8fce9acf359c5ad84d11661359e24c95029acb169c2d6861695d7028c1ac8c5518ca2bac66693c287db0fb430b47058bda34ec38247578b56168c3ab86108b2713442c94d5f8cbe095c90a8fea8b2710dc2c94d57829e430a6a9ce552b163a42638c0d318e1353645b8dd901e636e26a3cdfd1a8e06347304d49875e516a69dc3b3075e186238cc3ab0e3134860518399071a32fa674c2dd05c6260a670c00d168522e6326864b13b1223645c88e306b6223265ac19b1d85316e0cd8ee2981b33a475249578476255a3c8c4d10f212e260d287a4969f179c2e48211292e2d3c872862123111c5e38b8e7c965742146994411882217cc561c581171212c252dc4731a6528ae7e98fc509f23ba24a4cee31caa06346d248a39b22390c0c78e7e8513003456141ab851206aa1bdc75306f50afe15f889e8ed31da46af8e19031e399a3b4c7691a9a063470147698316062469d467f965628ac62d4587980e228c66d44118822301c28e851f0be62e6455c4533a49a3ba2208c53308e6) (ReplayFast.packedGroup 6 0x115469c44918cbe1a1a246c7171d85106ea868b56882b002c163832c87df0e9c87c4085872a02121ccc2e3130d076682881d887070e74616437b862e36f21bcc0991cc10b6e18b8d5e854b0c64152421f8a0a3522001c395000507760178c88824f13cc5f040a382620b6a04bc3af1209003e879821e8017003c031805f012e12c404b800f0016028c1ac85b10a3a168c31987bf024e1a8458d817702da0fe45ff90cd0aca223426988b4824f003c3df80970016028c1ac88970fb62ebc0b590cc812f003c2ce800b0b5614742d1851f012e141c28587ff180e18441f7409789e6003c20a86b8801f003c6038126801f002c04b814d001e44aa093c83f19b6003c05183591c02445204bcc07024e025c66d8bff107e003c00580a306b216c428e85a30a3e148488a8b93079e2ebc0b58e9b0836028c6678c03185232fc09a93d6824f20fc66d800f0016028c1ac8e6c812f301c66d8bff107e003c00580a306b2190428e8523222a38045d78547192605e441a8c4713b100ce09f931e801f002c05185ab0b4600cc66d800f19b600cc41f800b0146168c3198097024e07742288bff178205dc0b483dd0d422df41c141dd8066028c0ee88f2824f157c005819d0c82147428f8523163605d40bc848d17fe2e5c94c88352186311c4ea856313a5025e66d80a3012e333c2288379178e0f7409380330a3a2b142d1863301ce4924564882713550de666d80a3012e333c228800b1636049c1eb8cc70a12337204bccdb006620fc00580a30a3a147c319857f01ce025c1bc837b02ee05a45be8acb08a20e0e5718c2486f7336c319851f0a3a15fc073809706f22ffc0934379814607761ee8bc8824f00cc565409799b600cc00586330a3e14742bf80e7014619040ba817917fe2df456583d71992324c652829f134902161ec80bf280e443420b40338016028c1ac8e010a16107404b400f8a16003c3088c051571003e28f851d0afe002c28583b30ead002e05183590a3a147c291808500c2012c026859d001634b462088ef038a2d4a005c0850b3a017c0308063001e028c1ac851d0b46147c291803311c6002c27b922309621674026804b0146147428f8c4f18be03f629388ee8017021400787bf001611842544033810a167402480471175002e2ce804d1a420124005804b007a028c0198c1518c232ec66c812b03d60d242a2837b0d89021600780a306b20e0c2488e01075e4ecc24880a306b216fc1c18e01075e2ebc1e78085001e168c2918633024e483c258855f2446053c0a18c9f01fa2ec40b986a1188e26945fc41278146483c2588c6b0286300c60c873519ba4b4c65f4085987a02141c1800f0146147428f848f27d6483c2308c6b19b2351c09380790eee0ebc65d8cc519ae01141a488cd182a04ac0ee8045014633641cc803306b210241ec837917861d4c36281f503e22f74639887b18a107760518cd9187a02141ac85a30a46488c051839900660d645558c5106be07c44304127814631ac66c83990066147c29181270292053c0a18c01191e305406f81f716ca0a9c15481dd18c1106e2b18b4a87070e0c007851f0a3a13ac6a343838706003c0518cd91882333c71a84511686147c59f86610a3a2cf42d19249264e2c221c1c00f01460d6428e851f0a4215fc24883cf1c02106c60e8c9314960e0c27586d113f6003459f8b0519820d2440f8377010a154c61d44918b0e003e31c863f001e124420a85050dfd1ffe2ce8cdc882b1674026804909e6028c28e86331f66105420e8565119e2a6445e835b01ce23da20ac7bf0b3a0134025804911a62f745ca8d210016028c0198ccf1832105465f47bf9f661674026804b0092147c66c8c611976226c4684491801e16742d585a30c22124237fc7bf0f3d1ae605183591c0216740268d210092002c02580331f66233c44d856507ae2f746618cb7082a304a2b2c04d009216747d988cf1532012c28f888f11e6125c62f4491801e028c1ac8e010092011c66d8491155a0f5c9494491808e013405183591c0216746638be507ae1594440400f980e2bac47e800f148e30842d185ab0c262d1c21286390a0a1ae431f83af15e651b45728db309221bfc82d87ff12692bce31c86410a3e148c0a4814315ca00dc6da86fe95732ab455c4aeb8a3e14742bf800f195a31e2556c51f0a3a2bc4579856315f123f647e85ab0b461844523c48d157123f600785ab0a3a168c28f8cad0c2e15fa479c51d0a3e4e8245dcc19031a2f922d9c3d7082d123628e851f07dd003e2d585a30a3e148c2888517012e2eec20e8423001e138c24693f70b662f3c0b8816f15d6184c63a905925862ab45d645b3a10a31e2246c00f0a2e025c2d586410a3a168c2918cdb091a2bac30992990b65123628b809717fe384431c85ab0d7614442718c211766168c28f852311e6184c45d908515ca4164629848d0ece4e52246c0a30066002c5e790bd148e05cc3758ba925b62eaa007c517107e025c2888c210c7216ac31f86410b4623f4278848d027a1e1482d8a2105d2003c575829d0402184a007c17102f6003c63c4aeb983a324c6bb48fd8a2e20fc04b8511184218e431f84f108c2123466d8bff1c2216ac2d188f30c2622ec57280a30066310c6698cdf272a021474c8cd5188923ce60e8c78812f028c66d8bb9012d234e7d9859d009a)) (q (ReplayFast.packedGroup 6 0x46a479c454f9e36078c63f81f71866069c6a082c51e86153c8ba46bf805e205c37582e32acd02360468f39235218c479e808d1e7221149fb82b3024205046ea8125035e35e405a8f29058a31fc35f4845872e0e447988f3306964b2a35fcf1b005e04c485e86eb1e7e114c051408d9e5218c479e839b01860acc09081411e364fdc6ea802f00da01cc092813103320b147838c7f008642f4375808d1af2062c73986bf0186375401786d50dbe342c3f6d4331e7d02366ea8131015600840468e7327aa559c778827303850ace07982b28c633d049f293cf056739cc00f818b015e35e2098cc7b027204dc09581311e7a3c6c7168dd50f0a03ac9fb82bd056618c423685268fa3017c03980750bfd0d8e09480df176a04140f186eb11620e843a78f431e6215bc1b147af89da361a3c9c19b0b211ca60cc862b066a0f9a30dc61b1325023e2f7908b233e05b431786352016023a155c1cf0476083c15546718ce21ca23c1c425048d1d5e82d86d102fd195e33786568e1b012469946fb91b657e413a46f581a24d8a333c4530941195e2f281cf20f918b66b882a91a8517f60a98d328b3f48441de87930e250e062708dd909c60e022c8c00d087513e6a71928124cd12762f48912893701248aa423384661e0a21dc43b14e62d0c4a8948311162cd4a6a8b3d0a322aa4582443b89362d0421d89d10632090c1248f23064a2d0a24dcb430876163c4e8443b9686466c37a41f1a0d21642035c06b03e210eca6a893d297e2b1221dc49b087a07c403594d5093a099c21d449d9426125c333443b80d6535421e866903e2420c4088749101a1ed41218bb70abe2bc433d849d010610ec18e9562893b0c8c34b86a10b4216a43f6831102b215549368526893701aca6a843d0cd207c4841880b0f4620343da8bb70ad2560c562443b936615a45db41f180d610f40f88281864631f20f8c6690d5e202c3d181f1136e0b8ca718ac883e319a44488ba715c21abc21c880921322fbc0a98abd097901ae27c920700d50306841880d0f6a2eda035c43d018207c44db86692106202c3d1880d0e1a0a042af85691366406c83f890d062a01aa140cd0f135507c6060843d01ce26ac8cd862f1366499c0f8880b136a541a0f8d2671906202a060c43d0cd20c5c12b89410e7e4af43d187210cae220c16d864d05c644ec1bd9545093a126c316833d050203040f8843b0dad13e621e866924ce202c3d184f9240e265227cc84d1fd510f649f843d135a00ec2c68ada80772adc11b8ad9290a2b3c1de84f914a6167c5078693127e22a42fe85eb041e4de44d68e5f063a00ec56a8ad30ce623ba2fecad715b224fc11f8237290a2b3c124820f0b8631dc422459f89f2294c11b8ad9290a2b3c34987e30652497c56b90f30bae24fc55b92610b862b5410783bd0d9a146c2cf44f9846e2b64a428acf110a3434153893f156e0c640cb40f5824a03d445a4237846e10f69038ad887330c644794237846e2b621a1c5db0486170c10886ad258a1f54a9584f90bf908de4d6834315b608dc49f434385c62b44444834314a62e9c567887115810d0e71882da846f08dc2e6843d03320d0c52995c9249226b21a1c237087a06642e68ad10bde1a643f1937907320bb43ab927f1b06222c71b8ac1159e063c093423795ae2b4437d87af046e0ca41a18a0e8f5f1bec1918ad88df72b5c5688a5315b2517c4d6832515ae294c000823f063209247188f1e86871ebc56a85f10ce60b7411f819b06861f443a2443d95a2066c2478e311dc108de11b8f730632294c5778ad8846f26b41718f5305da19dc8938249115244d20cbc3bd0bd6029c92d821302ae185437b87370e723ffc06090630eca1bec21e82371c5248240cb81e7071e04ac5b248f3833654aa477c5ed0aea52da36dc51b0cda1b6c40048e393660f444fe4689954e267c32685db0d11234e2d882ec91a30b743f4468985c61a22417c359105d1cc639885630ad225e2398c97112e50fa60ab873087c70fa41f18540919f4f7429948cd80fa021245ec377185d0ab651a82ad152522ee04194aa916b1e149b5829e9137544494c94eb0539225e2e58e250c21223e2c28610911b0c6c5a7488194be2afcaf58944896f0c7c428423d896e055c1dd86230479203e3de8799101e11f243dc2432af1218652889e514192136528849714a520fe88e83f48fd7084c3f586291779207e71d8f78903b2d8c3ea47ffa5c214ca35bc2d102a22fca005c00b0d6d1efe00593088c0b002c302477780162a3a3abc00b2b611d4e0058e64850b002c14242c780160b1a38bc00b16f11bfe0058da48db3002c70146d180163532362c00b18e10fb600583ec8357002c0d546b980164fea343c00b1a550b0600582c08c8b002c63746418016307a044c00b011118fe005881c87ff002c1ff42d580160b522e8c00b0ba108d600582348c73002ca53444d80161132319c00b28c116fe00590308b77002c96f45b180164fd2143c00b050d16ae005937e87f7002c1fd45a380164e322cec00b24b1161e005884c8acb002c80640a9801602a2077c00b01dd154e005905688f3002c23c4471801611c22a0c00b0b75149e005864482ab05548c14523810606fc2a045218b961b6228fc5a90b5e184228ec1250246007c03680aa89d7002c34c8dd2895312ac2b5445598ba) (q (ReplayFast.packedGroup 6 0x93c03d808d1a6101ee13b8ce7005a01346cc805f003a018408b8d6906f201ec1c9838d071e0e446d68d971b3a368c9678d6d01922084a3d407b8356012c0248d711a8604b403d80e5066a35540b88d8a822f339c0d5804b009218b46b881e91a8604b402f81af02ee05a46c58d5501ca36ac08b86ef0666000c87585090a0e36746d1839b261509de0ba817b04ee35a2127c01b00c209cc12781c31ad90a16199800284ef0cd46c5424f809209ec13b8d311b1605dc0e0c1711a6506ae0248d43009a36642318da308c21e7a064c05d00c208841278002811b1bc4665407b83d20aa45b2404388ae369a004c27d000d000e0218003011a3ab403d8009189603240a281a080f7023475680090086312c03d8dd5011a3ab400480431ce6312c064800325f23cfc79e835d0dd646a437094031e71010e7a08f3f008606ac799808d1d5a0024716800302d237540e08f39071e0a146bc93fd1e7a118c22984f522310a1679f808d1d5a002471681691baa05ac68581c11e7204a40218003057e114c8ff8f3c83830234756816b1a1605b479181691baa3cfc02181ab1e660024716804100064b845d08e211af23cf478d80b30722118c2298bcb189a1b9416f86ef1995010e04680431d5906ae0468ead0086023475682851e7e023475693811af205a46ea81c108a63cf423781aa8383023475680091c5a04a40018105057e1bac79c86e101ae0e8ca33942e835702347568003192e381a097c0cf25f10426145852681630e9c5d285510709010e0048e2d01ca037c3228e72801300246ea813f000636140d78d791e52403ca18931f019e4a2479c8d0b1e3604cc0218e7322f23cfc1628c7f02124fac79e4043827e000c6c2900f263e3ce46bc80cf1a16010c36f87ec808700246ea8f29000650c49448f1b0266403c09f931f1e7202c46c281af005e1ba463493d5259a559c7a18ef104e6381c29b93cc8013002478d8c7b01d604fc79493710f0a41240ba82c1058a342c79e8f3f1e0e31fc09d8043025d0426059802d021104be016813f0006403c98f80b101923ce46bc8109a25a50ca004c0eb025d000e0018e2d0012042479e81351baa03ac09d8f1b025f50ec79441099e5200240018e2d262604249fb87671baa04cc78d41098012000c7168c7b08ee11b4293808320b63754099853f1e3500260d580090b4501ee9638d0a80133d040018e2d001237540d581691ce6124c79f84f327ee142423081c11e720e6c0ba84a11a161e241ed80bd287100260d58f41000638b403d81411e7e114c01784f318f614241ff8f39073604bc739835d01c24f24373800908c2342c9b88123004a0aec783804302121b5c71c81e51e862124778412f8a123ce479f8453059204ba03dcf3f08a63c6c03d835d1ce60acc0d542c9a702113a159c10704f205b4791412f800638b47ee8461027e03cc79f84f30a1250f479c938118722c841ed828480f706ac78d807b1a161a0c7a186eb0e02000c716813f019e04bc15983b1142e2fcc0f182051e0e3bc4021827b27864ef42928f3107d651e2159c12f000638b409f8f1b00f6342c79f84f30dda1e3c3418f430dd600bc63d8f390736199c230937102464b1c0d790bd18fe30cc162881b0592154a097c07b1a160acc79c8109a58e113a03dc009011a0acc75640098dda1e3c37586e109263cfc0018e2d09e63ce428b839b07b604fc3338a8108c235ea001c1ab05660d8c6ea8003017a18c2001c4f305660c1479f854f1e7a0d8c6ea800300123cc479c839b028a39cc03d8f33025e05d4685802d00fe042404d8d790dbe1b8c02380c928d61dbc0f184170ae243047a1412f87b618c203dc2b3060a3cfc79c810f025e312c96394131a1601eca02412f89e60acc1828f3f0a9e3cf41b18dd5000600247988f39073604bc36f878b094207048e040099e720e6c097810f08a2515c250800918961e2496386dd1a1602f49f640039e720e6c0978e7308c2118c79981751a1602f403f83db01361b8c3b791c1082e3cc4228875100060d1ca068f428c6305d468543639e7e18c41828e731e7e04a407282b31e7213cc08286eb0dc2153c79e839b223211842318f3323823cc41eb8a811a16033c963844f0fa20d8a182c3050c8b05a46ea43059e7e0acc79c93811af2191409480df060919160b48dd51e7e18c622985a39e7a153e2838f40860b0a1415fd2d128650ace2848f40850b05ac68541c19e7e3cf42288f311e7a31ec0468ead028a0a1471680eb0f0a412482d86d902ee11ec220850d1e520ea450b943b06da07045df4285811a3ab40b48e73028a3cfc230810f025e03946258f411e52138c1428a1528264b1c79c801f00f6342c08680bd07b6565404d832d0dbe0a9c37942858a1206ae0468eac82630ad48c2408d811a0664683917b0e95046e23791c0811b3d040cd86311e7a0234230847b0906120479986bf1baa00bc0d58391008a04c408d847508a63cfa0d5c0bb016a342c9638d788237023423d84830a9e39cc35f82b318f6078c40c8f1b18fe07dc61981a71e86206c2d185270236414c4228305057e19140d58531050921160cc803890330acc63d814107fe20640418f0703d64fc47a146bf98f621122a7c08d09023ccc241847b056631ec794943b1e36153c35f8dd5108b1e1436c905a8d7f062c6bc81310d7e) (ReplayFast.packedGroup 6 0x11c02482931b1e2e840f24293802e1aa419741e5809a01247c78e4108c63e52004c00902c20792116c86b107648e445041e5807a142400b86a9008e012467b400980be017403080630526079401e8509068e0174025804700920184031842b001233e43c18003045a20a20f2c03d0a12018402f806300ba0a4c1a38153002e23840f288ad118e428423e434780be017400c8323240e367c6e042b39fa600f402f805d2852011c02488de83cb00f420e8d9f120503f602e8271012d005e07e81e5070a0e4c00b84e1150a0584159401787262c4c1a38019002e059c3f1835e87272c4c1a383930fc60b041af439387260acc8594393807a14241c943cd8a1234ca1c9c0470e190d7e3ec88e111fe22b446b835f0a950d1e030805f240e0bd41c9803d00ba012c02480630856467c6cf862f0c6e0b4413883470a122842138c05f00c6141413843478fb20e4c031803d00ba10ac8cf8647009618bc030805f240e0bd4024863705a20f348cd801d06da0064086908b062a367c1288583290a0d1a1e6c8bf118654f442d434780c2017c031805d05260bd402580470092377c7428ce9068e115460d84370df60ce476f4393a90a466c3ec8699007a017400b801d00c2018c20e85ef0b9a0f342a08585048e29221bcc2f506f103f60f2804700120e4c07e88ac872700f402e8063085e17bc21487d900c2466c2c28247293500f601e8385870a0174030825105e10e1645380470012029c412435f905223fc0e7886685e3090c0014271920e12b207ec0a7105100f601e80fd03cb22bc0238009014e20b207ec06100c61f64573806100ba091a01ec2710b9a492401e88a1107631f4191923910d500f62e6924923363874031801d06da006402f810d008e0024026804b007a012407e80b907fa30dc7258f0f1f463bfc09480df072a079436b84571f6d03f6178801d00c60db470e8fa501fa3c02178c0470012017c026806100c60d242f6881305e212b41c2840b1f7d03f60268fb1008e0024025806100c616147e3840101f909c60238009009601240308063115a429440687c306be0e4c47b827107fa393c78882a910ce0d242c283d511fd09c6026804b009209c42338867069223fa205c04d009601247d88e4f1e22118c42e440187fa151478843d58ac6119c1fe8fc68727429440587a30cbe013402588f7196a47242af855911fd0d7e852880d0f860e4c1af83d487274d3447f804b00920b5c16e82e310ce214c12f8e9d07261a2c46b43d58bce372c2af839380ba01841238618870b3d8c1fe8f5c86f30db43d943638f6a159c5db435f8c96231a1a4c04d009617b4a404347809a011c0248768860b1774997430183063da40c342fd849225fc00142f38aea54d216fc23b12b5034e06980a085934bfca0c42c189c2132c26485ad0c764d0215dc5ef0b7d0a9605394ed07aa0a9215cca0920210ace21890a2854b17741dc840b08010a462b08f9685171e140c242778b82177c11f8500849f1cdc406859683d7176c2e1824304221ab418c82a50faa2e620e3cff7200642920dccecd1b2a063472341ab833657220d1d4e5065904b610883bb02ae0c64631862705f904ae7628d5d1cfd045e06781a081cb066c18e94e0808703cc8fa401b8a2e144c23894108013010c00d80091b160124699856b06061f7203dc391278d010e03d8d8300ba408c0268d990012362c0b68d550092350c0bb8d311b4e010c6d5401b8012362c0268d990092350c00d817702da34c46d38d551b561bf4021c4f30a12141c6ce8da3071e118c9e4401b80920bdc03d8d8300be017403080631a6614cc2b5829309820bcc03d8d8300be01845f482b90db20bd2004c0091ad2010c0ba8d310092350c00d92071b4e05ac0268d9900be017403080631a4e0f3c39a8d970b6a0c6443e9595048e0f4c064d16b0005006e0048d69008605d4698831500f6360c02f805d003601840318e5d1a4e35b4845827d10a5010e0218ce700f6360c0648291044a35b2064cc810087339c18a807b1b0601346cc804b1ae2017c00d8d31044a35b402180c91c3a071c80d8dad0a8a3f94aa488fe81930074031836d1a6201246a18273000e1bac3b6804b1ae208946b68129001235a40268d9900c206bc29285371b5a07ac2a28393178a15cc00185f329a1010e0248d4319ce08946b6804d1b32017400d80611b2e0e341a4804304e6020c00386eb04461d3c0e280030a4a0d7c12883d917aa14e485a8d9c808708946b68e1d1b2e01246a1812901be01346cc8525008602366368104801302340048d6d00c2006c0e14009811a01246a1812b009a36640258d7100be018401881e501ca365c0648c811a62002437585b5102e3672072c0c901ca34c40468c8081cb01246a1804d1b32017c02e806100c6349c1e78116811b01346cc80491a86017c02e806100c6023469880e51c3634fc2da8d27079e365c08bc7351b4d039613980491a86023469880070dd61d3c017812b009a36640258d71003a2fb46d680e51ada4b3c6cb81170a4a010c1804117803601840e240e584e601246a1808d1a62001c3758701005e04ac0268d99009635c402f8061035e07940d182250372205c85e8ce70a4a36741c694631b2d023603d8d83052235b404680c9844a339a046c049033205bc699407b809601246a1862d0356)))) (q (q (ReplayFast.packedGroup 6 0x24ac2f3865f11d23a2c493855f0ac6107441e861904ea027c418824682ab05540c9880d0a71064e49b836304e90556494893702aa24c4852880d0f6a1df4499919b127105564948937127214e4406880b223a1e8c0c9892f02aa24aa0c9c6790a722034494893726c2450c49385ad0325055632f81550a5a466c4994539a14a24a2295c24905e224da291c2b5177d1406a91818284ef066c13b44fd94b248e44d944e7a4722a42250c9d7169211f6a528a78859736dc98f41f983f20b2a0b2c2670b3a0b440d3816488ef134426b89ae857b097c04193f70d720af414f44558cfa1b621bfd1ff0b123d9216cc0ef02190abe4138a748557103479a422fa18a1624754422996de145a01dc03b03bf17cc23e40c1956a030421d84e300764cec49e40c1927a03040538ab4818300ec11f819b156a13cc2f9840d084e0304753927d1ae903062c090eb210a358201dc0c1007608bc21d893d1592066c11489ab0fc65724528403b86fe2b1c506866f127a08bc56480c10bde179455a82af00765154af4832b014e077c2e693771356095416c82aa83bf2b1c49e8a0d039e445478981df1b4d0abe0e782af06ee1f143e390e90d9a1c0a117c45514a22b24060893d06fe2b1c11d8319045e283433b8ab5150a1854177445581822b241bf8ac7127a1f8c506823b041e397c4d5937915950306565893d159a03042c689aa81832b340608a5106422ba21bfcac9045224f423b8acd0cbe11544d5907510161e8c89d855f0cbe0dfc55a445588aa2b3423bc9ab08ee2b141718709127911de2ba85cb05e651449c5853c88ab01ac56540138bda108c00942299592163c56540c181822b1c1148aca818311dc06085630ace2b1422a8ac884530c642cd865f127a08a483a8a9713562034129808300d60c94a5882ef156a193c2de86a081832b2c3d1865f227626ac0608455158a1aa417b886104be171c192852a8183197c0608ac888ef197c40586ab0bce2ad222ac2f70d5211dc4048455159511de80084771595126e1e484cc88ef163ca4b89aa88ab115484f8ac688ab2dd433d886085df115459d42338772029c2f582130d2a08ec2e4926104661c4c31482ee88ab11dc19289cf08aa29c4a52919b166d11f6121843088ab115423bcb3b18fa253c59c823f086111b643d843088cf0f4c1e38a4888ab0c8c59d444f868632e2218c249000503362d785a901530334054442f864649ca004c0090ead10ae0048896878f00241e344218012389220bc00909cd102e00486d0880300246fd43ed801217fa1f1c00917350f5600488788023002400843cd80121e721c9c00913e10e160048b0e86f3002432c436d80122d121b2c00906c90d9e004896886bf00245a6434980122a2a1a3c00914790d0e0048a2084cb0024132430f80122812164c00927b50ace004896a852700244ac427180122402116c00911f5079600488f883b3002447a4165801223620b1c009119501e600487d280c70024460405f8012410a015c0090055013600480788093002418f886c808f371c2c8403d863e00241308049007a51542f78675010623ec34c9511269211e492f804729d615745e69450809300242f7925f04c2020c2e786990c26185c1d8842100924d2433a88f505aa23ec23c854107da0f8c220863311b2148c0268bdb053a157481c404d8012082c8fd879d030d012600485ef26ae173c309861707620124851912721e60c3c3fa863b25ea017c14a896d02c63aaa024c5ef26ae173c309861704c2497c04186990092149c35a804d00be082c8fd80619b0e164202fc00904c20a7c14e8205021636e2026c2c91e4a0a7a024c0090bde4d5c31d90b3120213a201ec00904c217bc92f85cf007a4c4418881d92a22226c2dc94eb05e60a7410082471b724e14a0f8610807b002401e82610106173c2f78699060e05942a083c3008e19cc81485bb0891011e34c85ef0b9e0c1c2a083c30c66098492f80090b9e5444a75829f053a03b4100802b048e36e40df8071111d00f613085ef24be449c879830f0fea4e2431d80930012226ca88836729d60e1c14f896d1c3d00762f785408033176c55d4017971213f2004c1e50032235c00b8009007a011c02483cd008e00f400b8009009a0124244850b0cfd006611681e500c6017c25688b3003200740309207233604341bc8842845b00f411685cd052508b600b803d009a012434f82710e35079600b8009007a011c02483cd0012011c024867f002e00f4285804d009203f67e787ad1f71012e2ea81ea802f002402380490dfa34ca004c2b30012012c00b920703c901766c68ee8802f012c00482b3002e212c4198161108e1344420401781fa012c004803d00ba018c2148d9f002e21ac32f90a505c6202c3d1891f10dd07960f2887c81fb0acc00480fd03cb05843ed40fd90fa012e07e83430baa054c0f280171fee439440882f70012017c026804b003a0124030806305ea466c34f908b06da18bc31b87b102e63414116855d05a219aa1a1c009186200f20f2d20701fb005c0a982b3001223b418c8ff7068643944818811213e23fc1a490f110cd002600480fd03c90a4e02e80630baa10aa07ec03d01fa0174031851102da31f4845842a83cb002401e80470092079446b849b0a1614ca0f2c1e502c2054c00b88e11c1622b20f2c009007a) (ReplayFast.packedGroup 6 0x22c47c4402d813a3d3c7c1813b00fa39e4002813f005a3dec240839d287a4fdc01380dd1bd24b2c7bf8051077e0f647bb821f01761b5a028d1c111cd00b603e8e79005a02747a78f830276001409f80f7194e01141c88051217a1bac0518de906ba3e12051d3f707d61e12028c07d1cf201fc04e8f4f000a04fc0f981f707be02ec7918f8900a20a4c7bf407d813a3d3c0028fdd27ca05a423084811f06379c6f48f7b02d634549c08d8b1f0a01f40598453014600cc7c28f831efe3ae41ed83c11641028e7c18391008a37a40178f4f1bce13cc28484751efe02ec028409d800a329c1ff86371ee64a243b382b71d6a50c427181a280a33ddc4738c86800b001408f81391ef6001475e80b51e9e04dc0d38f83073a0a3c8e08dc9258e4fdc7bb88e71efe3454051805101390a3e09c8f7b034e3e0c1ce8ebd000a02d40d793f70145069e09c8f7b074a0014a1b93ce82733af409c93e51cf2069c7a7818b279e362c00f90c90672000a0d3c005023d04e600293f71f060e4475e8045000a02d4051811f8ece3dca051cde91f06028c075c4531f0902ee7a781ef0175028e75e802f1e9e0ce4791813901d642f437580a281d73d3c0f481ef1e1a3be40d393e11ee502ee1478ef8800b02ec07584731f0612047bd8ebd016a001427b8f84800b3d3c6f48f8307223af409c8461000a3e1205dc11f017639e208fc11f1d7a4b1ca5e411f81d605f405dceb51ee502d605d80b51a2a4b1c6c540eb827a03ac23d8ca7023e0fae22a905a87bf04f40758ca703d207dc0f78f0d1f123be440d863e873b0e6c16b82d3a5963dfa147cf4f03d207dc7868c231f11087e02291c11ef500c61d5821f07be00c210fd1930a0a3dfc1ce838f1f123dec2379410806338f41698461029e37a401883ab07d60a3c75e821f07e2078c0f6804d1e4603440c343f19c7a04a474b82a729fe0f9a147c14f051d0fae0a783ab051e06021efc3ab27ca11cc257818108e60b3a169c3ab05a6052425642d3875612bc75e821f23a237a40da8f4f229e0b4c592421f818602ec05a8f7f1a2a362c1f5821e87830ff49c08d8a869714c42a342d787220e5c7bd834b1eed08060d3820105ae3d3ca378f728403206c1008ca701e24cb216bc2d7003e009c200938a877f30449664205840a14dca2e92ce85c316bc04441fb86961534297941d0aa206b4a478540800b00bc229866722321e243c680050dce42f4170810682c707ec0b1431b858e0caa135c67b04d6149a0f8c4d503e2460a17fd0a520be498214bc5d926b10a0e6798ce7031a3402089c2110632044a13fc3bd02ae10b4313861f0c4218a481f423f814e08fc2ee840d060a1f54388875f20e24842115c9fd2336280a10ecaa723362aca080c09b02020bf410e822b083a173c1f8809f1aca0934734422b85fa026c10e83590456422c18a85cf21a2026428c869304fe272c4d383bd0b8e084448d85eb04764d1a13fd08b062a3fec3dd870f294239f4108808e8457146459489810b8e2aa210ec09b02020bf4292883c820327d4080821d096613b462d91ff20e63f2210ec4d113e9061639f83988203149407fc3df16ad026e14b821d0ca2149407f8069030a227444c8a610b8e06dc12b831b042215b41159159077e07d404d81010e3e0a0a115c31b04ae06dc21b86510e161c84596868104fd026e108831b036e171c36a86df0136528c115409b81360c6c03f83c105fd061629280ff00d208740db934281ff03fc10e82e30e12251a07fc0ff05022d5a07fc21d036e0fd4434875d0f721eec0a980990ef21c3c22f94a101fe26041918184852f0a5c413821c852f0a5c5ab82970a4a0f7e1408068852f0a5c10e8b0115fe17348688a6514c108764dd85c513b613541ad83bb0a321ef414b93430f2e157c3ad83df080e08745de85f50bae2804501853f8b9a184225dc82717090bfe21b821104ae20ac17f87370e7244743cc8ffb08ae12ea190c1d303650a06140832101063d2c29f45458662412a29fc1df12a6092429ec23b00050a060ef853d05022d544eb858d12a514f60ef832318fa527c4eb895304920bb44c2831d04763c5229cc64b0c9a19244e9452d91ca1872295c0d529ae145a28ac8730b760602155c4d309aa10ea0cac5cd0ea602a430b408f80aa24b41b189310cc6023c49d819512164eec7f6408f86c624c40cd8055125a126415585ef0a2a08e42958ee11272173404782cb0c2d14ae1b18055091d14561b18055091e0d8c498819b00aa24b424c80032a2243ac77042ab86c624c40cd8055125a126449b824904860004754892921ee0aaa0aac36302aa24c21b1c195032724ac2958055125a242c1b1892f05c6538c3f987f10ef6426424b8193087224ec34c86630a2a09d47f489290af215dc3de921b07da249c08794fd0eee17f228ac77b00aa24b424b875512510d8e0c9893b290a24e20c9c055125a242c17184f9125501560ca890b00aa24ec0c98931162624dc27191e304ea159c1718fd71eda4fc40a58514832b481c49c41938a56015449d833b02ab24bc49488951255015649480551262197c0aa892f032a24aa0aac92b00aa24c4852880b0f46197c48f935b05c624742e8890a80ab055435489391256039c8cd862f1266064c497936109be249c02a832f06b63e2a0c9c0e70106242c8cd89330c5e)) (q (ReplayFast.packedGroup 6 0x1b409e827d0a8904f6130831120963ad409e885084ff042c428427984c209e414f814f0546080c1c9427982920e4c130814904f209fc524820b1ab109fe0a483af051e09fc256428f84c20c44825816900de052413c83af0662087c6bb427f962612c213ec21f1d3909e611983d484b7034c0c14233840e121a112c0d926c5087e17482eb0099084e6f5827d1df508061f9812c83f715f445d41f382da0c4a0f7c5d5078a31f4ad481731d6107b6675827b1a05079e5c281011739078e171865f137a26fc8f489a883bb544c4c041af85ca3f4c57e8fac834f052c7f241a380861e140c34147828e54ca0cbd1b311bd04ee2e783ab076639ba09cce1319da08947064133893e0df200ec699003903ae07586a6825f173463e90d1132a466c09789b28263077c4db412f862a481c32f812f135e26a42f386ab101240040358a4d26c904be90385c7042226a41de93508137026c57b412d987e00ea094c3031a65047e19a800482370cbc082c1611a6503ae2298dec81bb1cb471f40cdaa5e0da41d4850c81970af407a40c7a0e6263a05dc2091776091a02dc4e301760eec063805b12ba023c1f081572be9016e06680cb09c6031c05d83bb09c203745448a7b06ea13548df840700b62a9206ec5ef054e037446a81972bd60c5c219858713c1037613f85bd0426055c21c83e114ae167a066c4e3018e02ec588894b14da10e4109831918c5032e27180c701760eec06580cd164e252c53685c10bbe0f843cb879b21ca1faa066c4e30176031c066897d011e177409640cd89c602ec06380cb08720a94af58aae81972db4588895d1512170413f40c78fc6092406440bb957e10f44a280a70872220493a87e3065245ec124916b1ae5016e2f7925f0b964d3430886170abe11a405d915b0c96016c5ad8b1715262e044f682570db5016e21b80c70a361984065894b14da272402d8652819710dc32591830f2e1e543e192471002278412b8a88818f2bec4ff955b04e902ee2e586990b0e54848b093030c0a237460b94c881730c9c4d28004816f1574a068556816b4cf45c586188167020c2d88dfe81630ee434a8213241a17ac3b0409d863208ca046c24305bd01f62d482e080b3192443b40578b6e0332028c25b2b4d00c63498592805f2e7c0808b86805b37d413c8f6a80230044149850c804f3d4c7cb86831f3d00160138005016a3af2002c027000a38f40168d8b0166063c02b8d14805b4b1c0138d15017e01f2013c007004e3ae4016800507ce00c47bd83a3004e13cc06b8429079e00bc0168d8b000a38f40278de901be04a4082818f0dd639e4370942f016d00c6016802709e6001c7c180051c7a013c6f480df025201041c8802f0dae032c06b80311eee001471e804f1bd2037c094930f011a0f3c2b78b5d1f1100c61d481e30176052c026402d804e001c0028e3d24fa3af48b292e10059009e018804f000e01440138f8280a3001c7c180051c7a013c6f480df0252329c88c810507360e5c1cf839105ae1b947bf8f771f123dec29786ef0a9a332c15381fb1e1a0aa47a780a9078e0f9a018c0071f06001471e804f1bd2037c094804108c2118c7bd802f020a1bac01893bd00a100c60028e3d009e37a406f8129005e0414375874d000e3e0c2318f7b1f0e11840188ebd00b23d3c30181e901623c3202cc05903c6052c04e8f8903ea15c479180d5256a0e842848f771efe16cc7c2409d8296001471e804f1bd2037c09483c7074e3dfc61582c9023d00c60cc80051c7a0f9c0c4917b1cf100be0038f83009e009e0758de8800f009c05c8ebd016a13cc0028e3d009e37a4094802f00820f9c0c48e791ee63e1c04e91b31efe000c7c280dd02360ce436a90bd1c123d3c3b586eb08ae053c0038f7704e60eac01894171df23e241018383018e0f6c68a411b81723af40028e3d031239e404e8f7f1f0e0e3c1ca8f7b02363dda06ec1e703e607b47868f4f02623be205cc0270a0e3e1a05bc16b1a29009e05c80b71efe001471e804f1bd2037c094802701ba4e040b5811f9b16345415f8f8481bb009c002917b07cd009e0028e3d1cf2009c0c48ebc819700141f340b981721e4c75e40b9809e37a47c284571eee0eaca1040b7816e39e40028e3d031e578205bcba1013b001497083e6809f013c0b480279cf2001471e818f004d01f68d48f7e80af05ac73c4051a3823dda027cebd000a38f40278ebd000a060c07683e72366000c19c8f4f260e0052027c16f005b062473c4005800a3e1a013d27d1b150016002809d1e9e01f473c80270a0e11cc74993cf1bd204cc8b98f7b008a4f8c7bf804f005a04bc68a404f9e9e07a40f981f703de3c347918f8904023be2016c1dd192e3dda013c005005a009c68a80bf00a1009e0168027009e3dea013c005027e4b1ca1e8d8b004e02e4169404f809e3ddc002809d1e9e01f40ba8e791bd23e0c7c2813b191a01460288f7e809f001404e8f4f00fa00b40ba8e791bd203847c18f8508a6013c791813f00a23dfc05c86831b163e241d680ca80a31424019404f9bd2013c02b80b71b162294a09402d9f0600140168d1502ea3e146f4845300fa39e46f480e1013a3d3c09d80511ef601141c886d703e607bc05d8f231df23ddc56e85250119014603e8e7901c20014067809d1e9e04ec09f92c7073a06bc36b81e303ee) (q (ReplayFast.packedGroup 6 0x12e121931b00950afe90381ef057a222c4d18113138d0af6097813083df0af432f85d5078a3ac48459207233607bc0b995a5080e222c25085c30033090c00c42bd83de222c2ea83c51d62054c1e7920708620af493388092002090c7fb89a2857b090c91c82e309f21fba154caa713fa0b9c5ce42a58d4633443524069854a481c445919b00d20aa415e89a707ea1eec38794a103250af68cd80690f6e272c04e891a85530a94445919b154e2c8c04e8976854b481c445919b00d20a9455389fd15ee17549b083c516d23ac4331849714650a96903888b233601a415289bb211617549b083c513c63ac4331849702e620f41fc882f14010a9644582a5294a2982152c88b2336422c2ea83c51d6205cc41e83f906b23fec3dd8725036e209caa28ab0853b266c546882715210a5e1b89469016909062b38296846b09043eb4215a6ca137c11a82148527192432689f88097267c02588e2851716340aa4287a4ca09fe9fb817e8437086c42f8ec908a6370a13eca8d292e1cdc831896124c22c5213cd49d152909c687f86ae84d30c5480d831d13ce15a44f5426180fe021212dcd6507a6173400e42598cda22f209ec5d10085001e00384e10279091631d929c846b190c13480f906cd089612c843902ae494437c90048347068c145421b90be114422b8dc48087137cab58a2723d9001e26f82250a26137c02191430b4e52bc9b2815f2ad605a40b6821b000e1a944d282650971089602185f309be4d84112819f0a1641142444225a286457c26f80430a65086e26f94af087e122c244944f0a19010e2f984df26c24d94021906f0a1e45e210bc08d0005085633e823483fb177c2ee890e83f70c7c0b481c483cb08ec4a941c584c212e2084c083021106ee51d8a7483674cfc8c6861282fb03b4143414184c63732078cef51e061a0c782406181e229040a08a2900c22914589833b146e28c450f8a192ba61e5c831926112410186078806114810506521814101e2290424c85cd09e61184924848f23ba26320a0ca3701e229040308a45148652145188a1f086a31f418a85cd14324344afc8a0681e3290c0be80f1148a071451b81b3145213945188141143106ce50f81c5146e06ec50980f1148a06cc33985f111921d0c954898d04860c741718b82838b06ec509817d01e2291427192a91452000450f898d05da125c8ed41bb94320a9449041b3947e17cc2bf85670366481c521417d82fa290a0d9c98d05da200a0bec0f1148a17cc8f19207147e15fc4c682ed0ace200a0a0c6c7143d04f6000851081e303c45218a1f2552284c1e88a07101e222c51840f1a4ce20443a4898d05c6090c18e833c80c301845218a191462197c2f385cd18fa434418a873b140d01865219207143e26344459239140d006e03080f11a760984005861901061a7409e829f029e006ca3d413d829251ec0a484ad08e2144a078c06100160984041869d01e204f42388a2b0b2104f6078848f00c103c603082610016144c11982610d3a020c23880d79bca091a030d3790016145c4ba8ce080bf083c32b405d8a2e25d42c840578b625062005c05d0016015c13c84170a2213c413887cc80bb098402e842307da08cc0b283111492119c6ac405d81ae4c7c811827e8017017400586770ce618ec130803d00ae09e402f80f101da018435a936d20964e242dc8217027a2924015835717164ac40fd40618a220182078c00b0cee098414f94fb00ba00f4478405f801619dc02e82610bde00f434e83110b5204f452486ff076235dca7d83cd02f90176005867704c212e40b4810b06224c4498f813d061a16a42338a49042a35641f6400b8d3a020c1308527001609c4859400b807a1a7404182610a4e388c02b800b0b52172c306831126a603ec224802906a6017c0b2805d1aed017e0e288ba80bb015c07a803d1bfa098413c820302ca01740028003066e475410d843c80bb091420f400b80ae020c34e805d0016050435c400b80ba020c7a5803d0d3a098429385ef00ae002c88a8e2100be02a44a4405f80ae020c01e869d04c2149c274800ba166449c8b085090016007410b825a80bb1a7404182610a4e00f47a5805710a203c422483550046007409e80d300ba06cc88a405d80ba017c0d9d0b30a1235da02fcdb7263e060a02ec30702d2208a02bc2610106015c16a803d0cea08b40ec935300ba017c4288169044a35da02fd4fb04064a0c8fd805f11e101761308083053a07f40d9405784fa098402b831100ba09e4041869d08aa1134147829303760792149c343263e1ebc2c8428f8d3a115413083112096148c0d9c1b303cb05740f2427d8a8a015e09e808306be0cc402b421580ee0ec41d49223209e0a7202bd217042e08540f285b900ba09840ac802b1bc6015c06b81650099015e10b8215242e0564015816100ba020c1af917900ae09840f285b90d3a09f4212841d0686034c1478479149200e41f18356851f2ddc6c4828f0406359a147cb771b12303213ec4ed0f523ba20b2c16910ca080c14f413d84c20364119824680bb0984041813d03b219e410b821503ca0d7c2dc806d00e6059490b827f02964a447ab8a49283e0564015835708fe01720b2c13d01060d7c198413d80da01d413080830d3a412c188813d04fa0cc410f867d0a4605944ef85ab147240f213ec26100ea) (ReplayFast.packedGroup 6 0x1404d806b002a128c0258019063a26da00cc243000651cc00c404b802a00b4903804b0601006628381630aae2bc47eb4015805a422c04d803b00d2466c9038c7d0032145c0cf801501d605a45ef81df03c500561b783711c32008c03b80a10029026e016919b240e31f48458019013630fcae583711c32145c03b8015a9a2005204dc02d2336481c63e908b0032012c0ba819f02d602845ef802306de026c28380eb0241026e7e98fc507ae3eb2025c02d0032481c28b804b251603446bb404ba11609a4478402d8096006404d851709260c8c18a8069240e00b432f86af21b2202c3d18feb057a47a44cc404ba336175401a80190136144c28b802d0966012c07f883c8097466c2ea80350032026c2898517005a12cc025835907e603fe0b9809f09e202ac52d404b8032026c28b8493064601a4903919b01fe1f7c0258689247206ea07fc0690cbe006404d851709260c8c18a9207005a499c40587a321b23fac4d1409b86460c5400c9207005a466c0bc809b107a0fcc707835900ee5344001824303da128204dc199062a01a4903809b29c20af204dc179064601a400c9207005a466c04d8297187d026e61f837100ee5344001824323d61282034d207005a466c08089fd063a01a4191800480d300b4903919b02022a9c10889fd063a03fc21b9177164500660348019064631f417e4069805a006414083231b3e197c00291e9240e0c7415e4019a40e006420e802d233601a4080809b01fe0874aad822a80d3006420e802d233604c40348a7514b22dcc5334069a33600b42038019083a04c49038b8b00d204bc2c6836280d301a40c48a6280d307c403489988263481c00c841d233604c40c9803b02262c1a0c9d239059213f2098d19b1716481c016813124720af40c4c4d521c504c601d94a5022626f200cd207005a466c098908b062a006407f84a103de266441b8a748033481c8cd802d0262422c18a84b30032079c0c489a300d316340c94019805a481c8cd84070b8601a432f801883df422c18a90d9005907b625981e70312268c5518a6b1ff645448524189a4722fec4e389f9077a171c10892c082632e2c090813109aa06247d54131880e048404d813103c7297491c89b683130484259835b05c2079c0c489f8826304c404d4189a4722a8a098d31509f9048601d80ff09420f44157899881d703ac3538df31f5101a608082a8805b00b48cd920700d20c8c6cf8c7d05de028c4f389ef026243d44f540a3863a0012034d207005a466c137818900d20a2c4cd4069805a481c8cd826f0312048429c82ef0b9a028c32f923900d2078c3f88805214a26fa0f1c0590d0a27a42af934a80d300b4903919b04de06240908c7d062a146405184930a2e06640bc883d1fc6093c0f18aed00d106264f794a51529048613782bf04de37440f740a3a40e00b48cd80a3083a367c13c81ee8147466c016822905de481c63e85cd21a201a409080e70c6a07b45c585090a0a1a5c137835b1d9e03ac05181711c9206247414229a40e101c016919b04f22e145bd85c7045209f45484229880e00b48cd822884f3101c016919b0b8608a49038407005a466c137931504f227ba134c1491a3107b60f69207005a466c134826f054a0afe4f78a95293a2e12152d19b005a481c134826f03da101c14e827da62a52944f5426f84fa279a134c1ed080e00b48cd90d10b7a08a6903822916fe12ec4f742298646481c002826904520c744f542298bb620742fc41ef85de079c27389ea83db466c20e8b8b005a0bbc63e81ed0a16481c191817700d203ac09041ed98fa481c8cd841d005a0bbc2888493064601a4090c12116fe27bc3db8a94824304844cd8113137d048632f82db1fd62a3441f87f880d32b7c4d794a514a900b68cd9207005a17340738069201252bc70b85ad0366004497082290a22233c074c3cb0b7218dc02184a506860754a478cf1023a0c8401540118a2614346b28e69029a0042034c4df005a31f42e6806901d207bc903919b111601ac0908b8b084a1424152826f057e05c48d882d303da0f7443141ed85061d8c1438d1300e6072c0f642d391be1d8c1438f6b00e60ce41238002857f14242e68c7d054a481c758817f22be416c69942a582e60f94758412189be07bc03585cd2336048428b8ddb01ae1c12090cc7d0b9a05b40bc82bf1d6100b603481210452137c284802c845340240b687f6805b07bc035919b01d2481c114816d02d205ac3fb8507187e00141b8933d1c324e8c6b7802d07b60d82114c1ef00d6466c152817904521a7c2d384cd27b230fa114c635057e1332090c069233607bc11482d326ca05fc03592c70242145cae58cfb29b2007c7154121845205fc963936503de034c5b7801f024234ca169d19b00d207bc11482d309be01ac16a919b00d207bc074888b04520b4c26f82df05c32a8417842df80d60b545c58dfd04de0b7c53c8aa3150e29ac1fa866922a2488216fc88d05f22c7a16ac2d50a2d0b5e6058d111eb10b56ae58de511e205cc61f42d3911654ea114c229201205c43fb4229a40e416c8cd81ef09be01ac1149533054a2f440bd82bf22be34ca15fc34d187d08a60a4822881d3481c44580e9132e0bfc0c940e9a336481c0f7888b057a012c15f82c90b9a044c4de835b01d227142f68f4510c50b264cf81131385))))) (q (q (q (ReplayFast.packedGroup 6 0x175404e80152552039400c89ef2336279c01a80591b3e266a02cc5c7002a006400490730baa0bdc0f5898913d6016424e8015003227a42f6831904220bdc32f86970d5a4b043f883b722a615042af90cb03ae086202cc0590bc21ab43f840e5a552005400486970032277433a819b01ca449c2f78195137e244c11d80a70006040653b8d6881cb005400c92a913d6170c4df823f1225012e0258009001a481c00a8019135e11dc4df82b91225012e072804a81ff542493040f18492085a072c0e5086e002415583bb096a429c3d2800920e60aac8c740a38632028a072c01900120a24903800920e6066c4c789a881b3054c21740d7820227f2054c3192ab9028e86b8184813b012c2308499002a0024247872a813700644cc40978032265a00ac0090b22005404b9269240e066c00c8e2f24d20f142ea8009091e422c4b78eb0812f00540048b1d02a6222c9038019012e028c4e081c713ed025e04b92671012400432f819b003200540048b1d02a6222c9038ff7132e510c04740978336006400a8009163a054c4459207134e121448d4015803200549038009012e0cec2c8919b18fa0a5c2478e2f03363ea47e68e9102ee05e40758d1f07ba00ea04bd2071116025c04d89a7132e26545ac89988137026c4d489bb05fe243204dc0090136272c4de865f20e6135c50d409b83360024204811313b641cc28187ab0eb61dd48cd89fc802b222c90380150032271c4d189b7013a245a00ac88b240e026c0518015132e26542e0823f011d028e00480191339026e04d920700121a5418c82110486170c0518019138226c42ee8f1d077208d2051c08d0732095c3a287b503fa420204dd2070012006429d4097801200644e089f7133a044c4d8408d8462448c1cc406b8a3617845de4069a0e6134422c4067850229f202ac0350055012e0048590803300242c8801583360b8c00c801500aa09cc004806b009641cc03485f3001249a42728787209a019c92984271d6a103c7b0406985de0a0401682430b8601a43a287b5060a298a035c0550be600641398009082247fcad68d1b001247fcad68ac31d45012e02a85f304e6012c3a187470f461b2c30e806b0bee140a035c009045e3acc8768f1880cf49a42728b190f0e4134929940b20b600ec75a8dde809701a402a401580aa0b8c0cd801500d63fb200ac0151116066c171805500321934139800900ce090c2e1882700d2012c541874304ea1e8c2f88673296e157c296401585c6015400c864d002a019c12185c3011a012c3398274811b066c326827300ce090c2e1882700d229fc0258a830e8a1d0c3a082750f6a1e8c84c85f1296e157c89d85fb0b161874311859509ea12d200ac08d0c46066c17180550032000413980090646025c8d286550502005483984d106fe3b6a04bc19b04e6002411b840f012e535400a409789a643bc8d6408d801202348398280811b066c17180551fd601ae3fe874900d30c74121834480ab09cc00482e3033601a494585892b5a01ac0168ee1001241cc14088e51eae015411d8eac80d70064004808d20e60bbc24c800920e601ac445833b00ce29ba046c06904e600242c495ad260101ae033828114f101a60cd82e3003209cc0048eb7286247fc7b39073233601a40e58ef500d606dc5a4406b801200cc71b86970b9a17bc63e80a902da34a2034c0091ed64d9c7b184f523fe3d9a025c661048100660cd831d003209cc0048323050241cc02591ff05c616247a4404b80120a04839827305c600240258eae8033066c17180e50012019c53e9073063a00643a1833e809756b475d4019863a0b8c39087a300323fac30e83590c4a157c0e48e70805b0c5c0ab8be280331e847fd8856802b005400c8a8d05162a5400482e3053a17342f781b3036e0bbc77a90732b5a3c0a00cc3230145005600a8a650abe0be436781b70b8e1c8c1bd823912ce07444b1401585ee09ba004c1df002a466c9039485005a000c00480191bba012c92f823b12e652940aa404b8b42434400a85f1240e002401680031bba52140ef919b047625cc3988a6502a900660ef8009005a000c00c85a121a208ec4914019802a481c00481df215e466c0168003290a0bb44688c9508da023421c8ddd05da0a4c3f488d104aa32443384013829251b2004d207002a5214073862f0b9a17bc00984250d2e107404490d1216614240048b8f032a00b458980190c6e466c0e8842318fa471c0258069051a0ad40bf83810ab901a60e086b680970a540ff8584805b004c00a9207290a1a5c06c82490b9a31f42f780e7171e1074868862f0c6e577404490b30a1200248e38f5705a1004e0168249005a00548cd85cd18fa2c4c2f7853f0412012c00983ed01ae145a025c58527260eb428b817702f203ac100402d802a466c903825b000600b4845804b1c1e0fcc654807727460eb40e58361044203c2025c00302f205cc289851709c6376c96390671bba0b8c73b8d8303163ada016c1df002a096c001919b240e00b402589d716920a0423e404b9286077c00a919b240e52146ee82e3009608ec4b9404b86b6012c26a846c80973dac7d593a3251651e2016c01504b6000c4a18c3f2336481c6ee82e313163dac7b183db1a250066282801528da37945b780970c5e42ca00ac069240e466c016908b18fa1a9435185a10c5e) (ReplayFast.packedGroup 6 0x90c1f683ab13e634ec6fb805280f347fc2858137094601e41f6820b048b18641204137826e0934158814d048a376c17a4245a3fe067c41a8244849b47fc2838f9c826f05346e7405380a6000a097c12f02c6166409b4249a1d61862122c21f05d2091c1d783ab0e3234ec0018c3f128508d618c82348487080c71342198cf6155210ac28b0b21084e0b6800483f7084c00241f3848a4d020f3c4091f7d02ee05d937283cb0ca402f41cf81e207ec91d41af8c320d2c30b418382ea05e46ff412187d2461a084c29705dd017e42c82410bde449caf3805f0f9245ec93e8df881fb05fc0c181090219017e42c81af037618f40b681690972095c397405384860792025c6750cee048402586b500a6144490285130ffe1a3a029c053009619dc33a927f0d6a048402f8673039e108c285838701f9073e02586770cea1ad4090867303ce4e040fd82ed039e14320f3c121033e014c02586b50cee19cc33a81cb2b2a0bb4286927d039f1a344628ce91ed9072e1e9824d0a3d014e02580530cee1ad40fd82ed04ae3db2029c04b0cee19d493f86b50242017c33981cb0002396c74a80fd031e36ac029850c839742c43f44065a70246cc01c404b8cee18f40328675009606ee254812a8097012c090863d0376142406a8249048e082428f81f3061506ee0dd8412809719dc33a81cb007249fc31e8065039e000c7a9823b0095073e0fd88a2839718f403286770cea0bb49b5856b03f648d20ddc16d219d06be095927f114505163438d768243164409081450932017a0a2cfcf0d6a3e5a090c675091d03c618f801a80cb28548bd831280bf19d407885ef00ca19dc3398675045e072c0f382210a36016411d820f039e07f402f86930abe4dcc21e85c924560862032c6770ce619d40a28675030a0c7433a864d0cee08bc16e8673039618bc8a087430e4254f403281bb0a4204820a2c22f063e2f5c0cd84f30396088416e81cf1d4250c48fe91fb05163c22098c7a3123e00ea021c2150085044679d8364817f39547da8fc8809f013c0cf9014809f05d40bb92f9017e141c167850b07e6051425682c3009e30fc0d78111026106be0008507033219dc85981ae82634a0c7b641118a16141c1998003210a23140b140bf859e4be42858507028a05a425682c307664fdc1f98c3f087a00ec0ca81311f8a348c74a8e5b1fae3ee405f940109f2044470a86de855f099c1864241848210c2156c3b3029e0132155c31f29f10aa60b984ce854b114c018420186320802099c4bf06f100260048132835f00240d7429d8012443a0eec00903b9016e004805a805f0024017425d8012097214bc00905590a56004841a85270024234428d8012156a145c0091a5d0a060048e5884fb00241be42798012269213bc009117109d60048bf484df0024a46426980123dd212dc009094d095e00494c484ab002488a424f80124a8a120c00922d508fe0049156846f00245cf42358012282a118c009146908be0048a2e845700244b2422980122462110c00912b908760048a6c84330024588421780122722100c009151107fe0048a9283fb00245ad41f980122e020fbc00916ad07c6004895483df002449241ed801228720f5c009149d079e0048b6083c700244a541d1801226020e5c00916d507260048b70838f002455941c180122e8a0ddc00916d906960048b28832b0024580419380122c5a0c5c009170d06260048a02830b00244f0417d801227b20b1c009157d05560048944828300244dc413d8012297a09bc00915f504c60048892825f002457a412180122d9a081c0091445039e0048b4a81cb00245a840e380122cc206cc00914f5035e0048b0c8193002432d40c380125462060cb130492002458980c8817303ac09640ab80122642051c00913b102762e882e91bfe2efc9fb81f902820e1404dc2b3065d025e33b8a84811b060c0c386bd02f901a68d4927d0a2d019e97093810a2d01660b082c080970b744844031801225ea00cc0090171005e0048326802b002409e956b017100361fd94d88013027400680170012006403383192552084400a869705de2ccc01d8a2508aa10cc6314019801a005c004801913b50026006809d006200541408a6f05de002421d8019139a163c0518b2e80630054006828105de002421d803101364aa4060858f0556023c13b8a788063002421d8019002a0bbc01885cd249226f40cd86f7122100c618c801505de002421d80a3002a0bbc004843b00622c2c95483250182109c15584091ef9005e006801505de481c5348016806300644eb40178502026a006c04b25520164004800d0032005c018919b01ad00c60258009001a01642ea92a90032005c01886650c4a41cc04b865501ce01a479d808d080e1e4204bc04b0baa00d4034c04b0012003402c92a90032005c01886650cba189483980692a4a02364c189c70336023439380d9132d01a6004800d09a242cc7e6848f27d611cc05591ff11bd00c632584d1086e175400480310fe61fec84c87730d9601a41ac84b52652468a018c031001214a2018c009123e00248398019255213444e58ce90062429c91f8153085e1e9c04b4031a0e6545a00bc64b20e6134421b88711cf6197c01884ff034a005c09b87710fe2030c034956508b6454c1ca80e3020607dc375883921790166004800d0096)) (q (ReplayFast.packedGroup 6 0x46a46044035803a139412880352bce03cc93f927d114503ce2c882512bce0074272803f0a3a37e201ac03501e6007435a8375003a139410a80a51ece16442668133012200fc17182cb042e079c0a040f3803a1ad41ba8591003a18d42728699029616440588641017d00d600e84e5014a1a6412182bb029a402c31a86430c760afc2c8803f065650c453b864105a238140d6803505ca076a052c0a504a2579c15a867706ea1644079814b807e46a402e40f384a2052c71092b5204650c412080710d0e0cfc1f7855c817f577c7298e8f24fa375a058c2810161029605f82bb266e53ec96480a4817f0dd42c894fb2506408c2148974814b164401fcd33007e00742728375014a0a2c67240a5803a139412882c5024602fc039889f05c100fe01f8445093500fe699801d09ca04ac3b38251018602fc9fb8375071205fca12819b0f9600fc10d80f31da23acc74f8dc51ac639ac76481e901c20e3436b80a504dd03ce24a922d1bdd02fe1ba89748163125471882b91bdd007615e801d01620c3c128832b017d030e33980b6817f1c747ec8cff0a3a1232058c01d06ea1324265937d209a111c1e593710b22504c6a982811d1a39440c78da0808f12e41b0401d86ea094400e86c11fb218f402582c70162011c0b484b904f23dc2058c59102da13ec9708d8e803b0b1c179816902c2057c1a3816d003a06a40d8831b0546162200ec2f302d60b1c0b0815f06a20cec0b6943102d203cc2c8837506f2162481191fb0b0e01c426291e521f200742de80b10062080405f84d7018502c665188e7103e00ec4a68b03016229ba1bcc2f302c2057c0b68169295e10041b0435184a24c7c71082e1063716e4a388e0485c30b846db42f38b220dd46c342c781e60af425540f386ea094434c871d087e1e1cadc80f3063601c40369179190a0b1c06482f306a10c6e128871d06ea1e1c21f95b90b221a64807837902c22e4418d4379878a28b427d4375891e10fc27282510e3a19d49f5837505c247fc1bd837d06fe0f2c1bc80a106010dfea22848e86fb123c8848303091e10fc1bc801686f71f842474375891e139421f85b9098d0dc600b8a9c86df005c4784369aa1e05fa0c8c08303210af633b82bc86cf22ac278436381ae1acc0f8436184f20012187c04b0579037e1878dfd048901ee06f846309ea01ea1acc35925c20bb4299801905aa0584278435d89c20cba1acc517282e053c8618244849311ac24742418492090205dc0bb0481035606a82408397072c12041af835e09021abc7e7048103c60788240839f073c1204097812e09020d9c1b304810046008824081d303a4120400b8016090215dc2bb0481007600e8240827704ec120401b8036090205ac0b504810d56ad48240831b17cc0c64353889e090201ec03d04810bce179824086972a6c1204345885609021a1c3f704810cfe5738240867b1efc120433bab4e0902028c051048105360a68240866f510412043359cd20902193c42104810c966b28240864734ec120424b8be6092a190cbbb048107560ea824086332f5412043179f960902189c88704810c461c98240861f526c120419183220902186c44304810c2e9ab8240860b3fc412042fd971a090217cd39f04810bde8f0824085eb20f412042e9a35e0902173cf5f04810b9651c824085c316fc12042dfa6e6090216dc34304810b563f1824085a716ac12042c9a7060902161d34d04810afe8938240857b42cc12042b78aea0902158c57d04810abe2bd8240855b15e412042ab8aee0902152c60f04810a5e30682408523182c120427b8c120902139c607048109462f78240849b17b412042438b9e0902111c5cb0481082e20e8240840f108c12042038c22090205dc0bb26ad07ee7338fb083eb13dc7b5416582da059209dc3af0275070e261887e836f0584155407d8b6e01f20d3c20b055906362958250829b1a643bb41118ba606fc0884147829a45ec0a38532829b1a3c0a3c2b71ed9041e014800481ab107428b91af061d033e6d48f9a818b245422e854304f636bc0c68d6a808347347c8402980524214020402980523b1419a8f53019e020c657856b07fe3e72014c3150082033c0b48d5b1bd605ac68b8f9b01aa09cc01484f307da031408383db07ba3e4c1d48f8c820f00ec22982911f3903167cd83cf0e323e5c09a84531b76041a014c02902d203146f5816b1a2e3e6c02080d5019e0c548118d0904aa3d4c4278e43079e2f2c9ff86eb09b63642014c029008205a40628deb1f3603541a38561028d00a60b480c51bd63e6c0678315005200842008053028f0a947cb40cf828e05a406741479d8a0cd47a98147019f09e4062c041062a4e2406280cf1ea60cd4762816b008251d4a6140cf862a01040629389040e070ca6180d11ead031611c885121a627cc00d4041800601041118d168083053418a87a91d8a052c08b81a7010609cc18a87a91d8a053400184f3019e014c7cb814b195e05d46f5816b026a3e6c73f956708a60384376873d09ba3e741ff85091c863e4c02080c507ae4f7c7c681f507c63e7a0d3c14d062a1ea476280531f2e069c0ba8f9b1bd6114c05141a7829a0c543d48ec500a63e5c18b817503f637ac0b581a71f360abc22980d8829b0a147a94137846e06dc0c440798ad64f94095405380f2080c8ff8507029a) (q (ReplayFast.packedGroup 6 0x137c270819f033a0c9c1228335210a0cbca2488a2806b005c000850909be138434d8037006a067409692c702f2001413c80cb007f0cbc4514035806a05d400084df002e00dc283850909e630fc21e84971f523a3c68f82611f7d00d600b8035006f0d349ec84cc806b000428380ea802f05840b68016804300c4002401780020d740834001802e0004a9d4017800200841a394af033a42ac0b081b72ada132426586350b5a169c00880cd05b64e1c19881b303a609b2000c021033a0d1c009805901820b0400080170a1a05a4002827904c621940b281bf069200c45c580ea804b18045ec82448043008402194af22860d1c2898511094a032407481bd062100861a380210a264b740128532800f0cb40038012804b0d1c01294d90a2100b600e802383be004a00ec01d001e008c2c8819b005a064c11882ef0b0e41cc01a81530456029c01b82490d8500de053869109d211ec05f403583261ccc115402d8b2200740ab819b024e066c06b86f703e1008e2c8801d001e008c0be81ab0455008e0cd802304521bdc10b402383360b8c016401d801e1644128819b003a012c01181ed06524dec27481e3047600d453b80490b12085c1718f16806b078c11d8ea52a22012410b90c32395008e0cd82d503de08ec0538003210a040200ec19b03fe087406380d8802f0b04270816d0a21004e00981e5002e0c3c060801d00461b4c3c284ab024a145c182817f003e034a011c0f103ca0bb412b862a803b07940608251015a42143f280af00e201bc036802301860d4a00bc05f00260c3c0f280c104a206740cf927f24fa141c28480bb068a072c01a804f04ae0bb400e801702d600fc01b404f863e071200ec0c10026067c187850703ca094405d8509039600d493e927f04ae0bb400e816b006e470471b8de11eba3d9c03d8f62807f03249ec84ea806f377c01f4035a4fa079493f81692b2a095c00ec2ed1a6d005e7198d7f031e39d2009c017006a004c0ba819f033a0664060800f04a20bbc00e80e301b20894081805b0579005e01a819f0182004c027816902ea4fdc0ce800f04a2005c00e8037092e02fa01bc43d09aa07f200ec20b068a0bd200bc035033e004c0b48175033a017c19580c1009e4fdc279800f04a21a6433b82bd0a1201a41a280c901de0b642c3834f002e00746c98d9b04c2338a00ec081031e393467780851c89005e7408cf51aa223347444013803a00d428380370026067c02b89f31a7a091c1508209002e180a02bc9f31a7a0a8413c403f85ae00ea01bc03500be00dc1228509007d00de128830b006a067c0ce8327267a00dc02b855f001e0304075829280af0ab4155804c807f0af4195403781822e84a078244806b007401b803502fe4b1c0c0805f0d6a030400782510d3200fc16f805701a2005c1b4807d0112020c011808b05a6088c28b800d06d6205462e8d3919f6115c01d405785be091406980170046007c22487171a6500fe34c825100be007401b8035007e05fc96381810d6a030400b808300ae01b435c8d3280af020c185808904f6011e28b800d1a6500fe0bf8209080500d601b80c127ee34cc06090852352145c0a48034806f0074007803f02de00dc28b8699060a37640e1805f02e2140404982d301821ad434c808d1aed00fe00e80c1006e00fc182805f04a2011c35e80f2808f0dc406f8017030d00fe02f801d0d6a1a640078251006e145c13d8639060a020c31b840b01820c8428b8dd903860cf4049816701da081c19583590d6d00de023803f003a00dc0c3800f0a0a22dc02f86b504a21a6402b81af002e020c2dd93ff01b6069c150832a80af005c14880830c71011e01f801d006e061c060800f1bb24fe4282815300be1ad412882df048a080c1b8822306d61af404182510406088ca2882df062a030434c852704a630fc09e843d05f61cdc3e1812e806f00fc00e805f0d6a003c34c817310e6145407c80fb0106003c02f850501824f7445b86b5008e355c06482c3006e0caa023c17304a20c2c0a28086807f007400788b702de017c0b88501012a0d0c6ec869904a218cc111836b0a0a03b49ff80c127ba052435a803f2532043435e808d0b0e011c232811f05ad011e21e87290272045411a8004807f0074282824501b6069c6bb4035864612b200ec2bd00270cac02f400f84a21a64007805f268207cc06084e1012e18bc31e863b006a14446ed8de500ae0b0490294af019a144c8d880131b0232cc0dc894904ae115c14f803b02e6007201ac251001e4d0431d863d0c5e025c160816902da12e402c84e100be1a6412b827911a63d3200ec3dd1961003e02e801d014a4ad401a816d09ca3f74a188169007e094407a800f0d7618f402340f580ba007401a816d007e13040798360814b017401a801d02da057ca1881690982139412880f50296161c14f8401053618f41318be7014a06bc9b6896d0595052e01f8279006a084c02e40f58d0e408a052c19117cd017600e803509ca0dd4128805d25c20294af381ba814b007401a80a509ca130401f86990d6a03d438b801681eb007401a837500ba4b842c884e5051623aa079c587065502961ba801d09ca00d4260803f0b2202942c380f500ba4b84195828b01b902961b0803f82c200d600e803506da0294272837505aa164412b80f3007e49fc69b40f3a4fa) (ReplayFast.packedGroup 6 0x7aa01dc00f03a100ce00781c8805b003c0e3402b801e0702010c00f0349007e007818a803b003c0c4401b801e000c00d84ef003a0db42e8832d003e49f4010816d020d008600784ef2896228c2418132803f003c00d84ef000600741b685d1065a45f42c8401d801e000c00d84ef087e1a6c2c8801d003e2c7401080911a6611cc2418975008236dc1f2811d01f9008600780032896007e007801d0036000c2c8816102be0cbc0578079019d0076001801d02c205b41b0401d801e000c58e82cb003a05e4a25803b0792547c19a401d805a001200dc003003a007c826800f003a000c00f91ff163a006c2c8401f82c2057c0b6816902d636fc002834704f2098c432840123fe00840df92b501d6014405a401b81623f3a001c01f001e13b47ce800f09da49f4015800f007a0cbc198801b14ee000c192800500660c0c383403d801e0cc4197801b14ee000c00283030e0e0b24807402b801e13b401182cb1f8a49f40158d2307b63f4a015c11702d604fc383401f801e13b400ed11f0b21006e18f800b0036215453b81a1064a0b22009c2b70632470419b400f803e077c009801d0096003c01582ef05ba4d6c3fe87492b7e08ec115402b80a6012c0ef8013001e013c0cd82dd00560954772943123f63daa015c2dd009600f401580d722821d14831926103e1013e02581df0026013a029c04b03be004c0078109100e0364027d35b23f20a62025c1df00261642015c315005500ee1f9803a8093192c32f8db104ae0b740418231045e13548df87bd00c21e541118a9e808b077c0a780532822123c6f2946d0026091406a801709e2144a020c25705da3adc0fa8f66807730fc01140398476074201bc3b90776064a011c037032a008c00e828902aa0b74332823b2b7e04c43a14023806e008c0ca403782aa0bfc0b14035814613540a04003800613b419980350b123db2016c02b04f20acc016828504b629dc890402d805a1624176803589da051c7ce402d89da3db2015c02b03be004c53b831d0a7a08a2015c27903be004c12d802b24e60bb412b802d0f0a0602016cd35258e46a41808c088057007c13c815d02b200b49c4802b03be004c007804b04a21b04274844122f64abc17682571afa068c8bc8c9900da0284121806312da1504064830903b100b613c832904ae0bb4183815902ba077c009825b04a24abc01681870346537c4ba92e10c5500b63629366804f144c9f28516803f0a9c0164017802e007c000869b002600dc28b80350082020c1ff803b0982105401c8c27004d010601a800109be4fdc01b8321003e0dba01ac0350002007c1ae856a806f00d400f800106ba01e201ac0170002137c03485051bca00d402291b1165500d600b8001258e137c6ed8de5064646c47fe804c803f000426f801f006a141401b804500820aca022c143095a511c1d98334806b01a400084df006a007c28b869b020a043c0228273052e1bfca888286808b000c13486b110161dfc11d81f124360882020c12900f100fe18a82b304f100de00084df1a4900d60008037002e00fc2608013006a0db404184df0d3601049ee8763082a009a020c001006e005c01f84c1002600d41b680830d360104033856b11d632f419686830b6218aa020c035002e00fc009800109be14146f282452362021c0cb8cfd05060f6c0ca403f806e0db4009803b065e37e201dc36d0002137c00993f702fe4b1c197812a806f00640b08037003e00ec956817f17a201b4056403b8032058400f8d330032058401b84cd088e004c000905b01ee4f3c03a807300da479412380eb12ae000a01bc01902c200d400084df07960c5c19a80912a1e142413f8d32806b00d400f800109be0ecc00984ad1bca050c056811b0ad500d600f800109be004c28b82a500060a5477083391ece3e5c3b391a911d5007e00f81610002137c2848507003e05ac0b480b9238213047ee84e10d3605b40028279006a02cc19640359f3637ac7218f971f2201ec7c9401f8002141c28484df0d36007c01b819d007600141598279019600042848507003e00dc01a803b056602e496388a300021384196801f07da00dc00085070a1200ec002809d04f100d600f83ed0002137ca5c80370a0e142427093f702ee0acc002803f04f20274196401f8002141c2848035003e00ec1598360807705dc0bc80b8803f01c403a8077003e22c401a80010a0e142426f84e10d360db401d8041065e00fa020c08327ee0ffc0c180b8807f228c9638c3f008210f200fc03500ea0004283850909be13841da801f01060db4022927d007d00ee20c8f8d1f263e5c7cd845107ae00ea022c69b26e203dca23812304d63f6a00fc03500e20004283850909be01149b893f7003e028405c404580021424283803500924e8c69b804504ad012603a807122ba4b1c5e880b8808b00042848507006a0ed403a8071002e137c27088a3008a2f4405c8179013501162d68fdb0cf6155c12582f0806b00041d684df238201dc03a80170a0e142434d84b309e600d4159800504f2032c0c680031a9e07840fd8463040100d61c5807700e205dc0bc85351a3a37c46a58bf1000602f4070807f03c207ec26c8453026a01141ed8d450dad005e00085070a12005c01a82b302f205dc05c8037075a010ea348244806f4794a7384cc806b005c01a80010a12)))) (q (q (ReplayFast.packedGroup 5 0x4600d824304163cec041834307e616941e1833500220c9413283ad04120fb4182817f08e20b3a013c01b02d6009c01c400d80361a6c00a8355201605ec0bc863b10ea00341824037863a00dc11c800305c6197c1384037803600fc12284070416008c0208003006e09a4933865f10220d8c47487492bae08aa020c1df002e006a01fc55f00062fac3f88805001500f600d869d0416090cad282b302c247bc96381790c6a18ec023403b80ee006a019c7bd001100be11482ff042d00b6001815705fe023a015c4330aca01ca010c0830025007605480d88027000c02c8023077613540f8865f0bd241d42e486c9041e203403587cf039a039428c82fd01cd003e001865f22dd002e93380038082000c02f803d00da016a001c041001e00cc005802300420ee4001802b06ee178c16687810eca019c20240038006002c01185c9001e008434d824d0cf6004c0298519003a0db436c802d088a1a5410880b700760734915401d8026014c037801d0016008c1fa87bb0e1e1724001803f044e00ea009c1d505ca4d74161400f801e000a005c0030016003e00a801a8017000c1e2800b23ce090c8058b5f02b6015c1058355115605bc0b9816b0a2e011409d93cf095a37fc17c803f003a2ff4062400b800610fc0308033088a111c31d86350042002c01587550f02418c930803a8017090c12680b703ae004c02a4003803e01e4005822300d21644001803304ce003c011820b05863cec010803b005617ac93086610e2a1f0401782df048a4bcc37a80d11eae577474e826d023a0d92017c2670abe0abc158854907da073418282e701e2419c2398e9c801f007c01d802101fe1ef2005c0690b22000c019801f086e0324017804d0046017403d9529005a15941af831f0016003c9ec828f1a7a0d0203dc01f005e03c403cc02d007657b4010405d80a6007c21b8003006601a42c880c9005e0134011835b0b8a097c28c80990eba49ac0da8759106a03c40168021041a00ea026c25f0cfa082c17a809f004a0c14010816b02f208b4016805d2bf1009612f84a50946087c026802502f605d41198d7680d313cc00d400380061644230806900ef012c17b406988c20184331801f004601a4743805300420964617802b06e6093415b8218800713cc00140738966093c21b80e280734b1c154400f801e00e2038c00f06cd01be007813680db003c0e74009801e0022034c00f0539019e00781dc805f003c0174063801e186a030c00f0529017e007827c80bb003c13a405b801e112a02cc00f047d015e00784ee80a7003c11b4051801e0cb2027c00f065d012e00784f08083003c0fb403d801e) (ReplayFast.packedGroup 4 0x7f401d8497004601241a581f90eaa064a009c0370006197c01d802300e61abc8f4880901464264041801320b9001e00d8007006a215418a802f0292053c25b80310006129401980d901c604841774033805e05240a78035096e00cc0118031000600e40c9811303fd00e6019802323d6000a01ac0370066008c01880030cbe028c8f4817c8067006c017814f000e052401982a105f2082c10283572a220c92019c01b006e0be42af8003005e12940c280a3042e26846874031803600bc0a4814f094a001c00085050082090c17c8071040a0a8400cc03d003100be01b8031005e000a018c01b000e067408582eb02a2046412f895f227e215403a803100961442018c1df0036005c1aa830d041604440b98bd32015001e0ef801b033a010c01a810b00660db400b8031000d00ce00d8003033a010c01a80f1060a0424011825d214a202484c8032800f077c00d836d002a005c1aa8007191600e443a4035806e028c00d803700c60bb412b8045002a499c00d803704ee202c3d184910abe05f417c80351ed5011601b825700c613e40c24043806e124c021806304ee484c0554043803606740a18149029e12dc0288df900ca15aa01fc01b04160ba401f83ad29de02ea01fc01b0416010a018c01b00620d549638015000e322c146849701b9)) (q (ReplayFast.packedGroup 3 0x5400c4003806e006c009800f0046002c40490010012064c10b800304be004401f80a9043a03c40b283ec800700dc10b800300da0972004c0370036003c011800b10161e8c00e8009015609dc12b82ed29123d4c2af831305bd002600e800b101242640368109001200b4a7e401d801e008c009800b1012400484c880d20c6007c01b801d24c208a200ec3bd010600440a994fd097a00ac00e4011803600fc1058011013e009410f81830609003e005880d20c6003c0c9801fa4c208aa007c0370006004c005880921320f3c3de80a301ae020c010800f047a10cc06c856500d9004e009801f05de197c357880b0efe) (q (ReplayFast.packedGroup 1 0x6c0018001002a001c00b8355078a4b1ca23800901060db402780050052228a002c01b03be005c1aa820b009e0014013800c8013077c00d8003002e) (ReplayFast.packedGroup 0 0x3be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32397 : (runProg 6 (evenMask 217) (s32397,get4 s32397 0) p32397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h47 h60 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z5414,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),(R Z6154 u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2885 u64 64),Z7180,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4472 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1311,Z5552,Z1311,Z1311⟩,⟨Z2233,Z6495,Z2233,Z2233⟩,⟨(R u60 Z3061 60),(R Z7373 u110 110),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z456,(R Z4714 u62 62),Z456,Z456⟩,⟨(R Z1473 u31 31),(R Z5707 u62 62),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6792 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3493,(R (R Z7556 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5312 u62 62) u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1813 u103 103),(R Z5830 u62 62),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2714 u124 124),(R Z6989 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3721,(R Z7760 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4234 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1088 22),(R Z5469 u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2072,Z6250,Z2072,Z2072⟩,⟨(R u57 Z2920 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4516 u103 103) u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1338,Z5572,Z1338,Z1338⟩,⟨Z2264,Z6562,Z2264,Z2264⟩,⟨(R Z3206 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5216 u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1533,(R (R Z5741 u62 62) u103 103),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7648 u110 110),Z3566,Z3566⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5335,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1848 68),(R Z5864 u62 62),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z7028 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3749,Z7801,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4276 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5495,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4574 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1379,(R Z5663 u106 106),Z1379,Z1379⟩,⟨Z2334,(R (R Z6650 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3263,(R (R Z7457 u31 31) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z580 68),(R Z5251 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5770 u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2611,(R Z6914 u47 47),Z2611,Z2611⟩,⟨Z3615,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z905,(R Z5366 u103 103),Z905,Z905⟩,⟨(R u53 Z1891 53),Z6010,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z7072,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3787,(R (R Z7837 u47 47) u110 110),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4354,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z5531,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6434 u110 110),Z2189,Z2189⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7296,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4644 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1405 32),Z5683,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3376,(R (R Z7482 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z635 78),(R Z5286 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1736,(R Z5800 u62 62),Z1736,Z1736⟩,⟨Z2667,Z6940,Z2667,Z2667⟩,⟨Z3682,(R Z7720 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R Z969 u87 87),(R Z5388 u62 62),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1949,(R Z6086 u110 110),Z1949,Z1949⟩,⟨(R u53 Z2817 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z5427,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z6174,Z2032,Z2032⟩,⟨Z2897,(R Z7185 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z207 65),Z4480,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1319,(R Z5557 u62 62),Z1319,Z1319⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7384 u110 110),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z5193 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1490,(R (R Z5712 u103 103) u106 106),Z1490,Z1490⟩,⟨Z2489,(R Z6825 u110 110),Z2489,Z2489⟩,⟨Z3528,Z7583,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z706 15),Z5319,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),Z5838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2718 u124 124),(R Z6998 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3726,(R (R Z7768 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4248 u62 62) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1100 22),Z5475,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2078 u103 103),Z6286,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2927 57),(R Z7229 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4546 u62 62) u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1349,Z5577,Z1349,Z1349⟩,⟨(R Z2290 u106 106),(R Z6578 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5224 u87 87) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1592,(R (R Z5752 u62 62) u103 103),Z1592,Z1592⟩,⟨Z2581,Z6885,Z2581,Z2581⟩,⟨Z3574,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R Z5352 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7034 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3760,(R (R Z7811 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4286,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5501 u62 62),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R Z2131 u106 106),Z6362,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7271 u64 64) u128 128),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z365 68),Z4594,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1387,(R Z5668 u106 106),Z1387,Z1387⟩,⟨(R Z2344 u110 110),(R (R Z6670 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3335,Z7463,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5261 u87 87) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z5775 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6923 u31 31),Z2635,Z2635⟩,⟨Z3619,Z7692,Z3619,Z3619⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5371 u62 62) u103 103),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7079 u47 47),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3797,(R (R Z7843 u47 47) u110 110),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4378 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),(R Z5537 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2215 u47 47),Z6454,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z7301,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4666 u62 62),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1422,Z5688,Z1422,Z1422⟩,⟨(R (R Z2449 u79 79) u103 103),Z6740,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3415,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z679 78),(R Z5292 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),Z5806,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2677 60),(R (R Z6945 u64 64) u128 128),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3690,(R Z7728 u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u4 Z978 4),Z5392,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,(R (R Z6100 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5447,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2046,Z6206,Z2046,Z2046⟩,⟨(R Z2906 u128 128),Z7191,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4500,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1328,Z5562,Z1328,Z1328⟩,⟨Z2241,(R (R Z6529 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7392 u47 47) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z5198 u87 87) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1498,(R (R Z5723 u62 62) u103 103),Z1498,Z1498⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6835 u110 110),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3536,(R (R Z7622 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5325 u62 62),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1827 4),Z5843,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3733,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4258,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1152,Z5482,Z1152,Z1152⟩,⟨Z2082,Z6306,Z2082,Z2082⟩,⟨(R u121 Z2931 121),(R Z7239 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z334,(R Z4554 u106 106),Z334,Z334⟩,⟨Z1368,Z5583,Z1368,Z1368⟩,⟨(R (R Z2294 u106 106) u124 124),Z6602,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7435 u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5228 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5759 u62 62) u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2599,(R (R Z6900 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3589,(R (R Z7666 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),Z5356,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),Z5974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z7038,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,(R (R Z7822 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4306 u62 62),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5522 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2147,(R Z6386 u110 110),Z2147,Z2147⟩,⟨(R u57 Z2955 57),(R Z7284 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4604,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1391,Z5673,Z1391,Z1391⟩,⟨Z2349,(R (R Z6685 u64 64) u128 128),Z2349,Z2349⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨Z595,(R (R Z5270 u87 87) u106 106),Z595,Z595⟩,⟨(R u65 Z1698 65),(R (R Z5781 u62 62) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6928 u110 110),Z2649,Z2649⟩,⟨Z3641,(R (R Z7701 u31 31) u110 110),Z3641,Z3641⟩⟩,⟨⟨Z941,(R Z5375 u106 106),Z941,Z941⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R u117 Z2784 117),(R Z7109 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3809,(R (R Z7848 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4394,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1282,(R Z5543 u106 106),Z1282,Z1282⟩,⟨Z2221,Z6474,Z2221,Z2221⟩,⟨(R u57 Z3015 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4678,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u124 124),Z5693,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6761 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3424,(R (R Z7511 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z684 78),(R Z5298 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1764 u106 106),(R Z5816 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2684 60),(R (R Z6970 u64 64) u128 128),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3707,(R (R Z7738 u31 31) u47 47),Z3707,Z3707⟩⟩,⟨⟨(R u4 Z986 4),Z5397,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1971 u110 110),Z6114,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2843 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4214 u87 87) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5458 u103 103),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2067,Z6226,Z2067,Z2067⟩,⟨(R Z2910 u128 128),Z7195,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z228,Z4509,Z228,Z228⟩,⟨Z1333,Z5567,Z1333,Z1333⟩,⟨(R u60 Z2248 60),Z6542,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7400,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z522,(R (R Z5206 u62 62) u87 87),Z522,Z522⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5732 u103 103),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6858,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3542,Z7638,Z3542,Z3542⟩⟩,⟨⟨Z758,(R Z5330 u106 106),Z758,Z758⟩,⟨(R u4 Z1834 4),(R Z5855 u62 62),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3739,(R (R (R Z7791 u31 31) u47 47) u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4271 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,Z5490,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z7248 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4564 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1374,(R Z5656 u103 103),Z1374,Z1374⟩,⟨(R Z2319 u47 47),Z6634,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3258 u128 128),(R Z7444 u31 31),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5233 u62 62) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1623 32),(R Z5764 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,Z6909,Z2607,Z2607⟩,⟨Z3595,(R (R Z7677 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z888,(R Z5361 u62 62),Z888,Z888⟩,⟨(R u53 Z1874 53),Z5990,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z7053,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3782,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4314,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1248 57),Z5526,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6406,Z2157,Z2157⟩,⟨(R u121 Z2981 121),(R Z7290 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4622,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),(R Z5678 u62 62),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2370 u14 14),(R Z6694 u110 110),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3357,(R (R Z7478 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),(R Z5278 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z5790,Z1712,Z1712⟩,⟨Z2662,Z6935,Z2662,Z2662⟩,⟨Z3671,(R Z7708 u110 110),Z3671,Z3671⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5380 u62 62) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z7120,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4406,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1300,(R Z5547 u106 106),Z1300,Z1300⟩,⟨Z2226,(R (R Z6490 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4690,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),Z5698,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2469,Z6785,Z2469,Z2469⟩,⟨Z3462,(R (R Z7530 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z692 78),(R Z5303 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1787,Z5822,Z1787,Z1787⟩,⟨Z2699,(R (R Z6981 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3713,(R Z7751 u47 47),Z3713,Z3713⟩⟩,⟨⟨(R u68 Z999 68),Z5404,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1975 u110 110),Z6130,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2880 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z5417 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2002 u47 47),Z6162,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2891,Z7181,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z193 1),(R Z4475 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1313,Z5553,Z1313,Z1313⟩,⟨Z2234,(R Z6497 u31 31),Z2234,Z2234⟩,⟨(R u60 Z3072 60),(R (R Z7376 u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4716 u62 62),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1476,(R (R Z5708 u103 103) u106 106),Z1476,Z1476⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3495,(R (R Z7560 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5316 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1814 u103 103),(R Z5833 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2715,(R (R Z6991 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3722,(R (R Z7762 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4238 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1090 22),(R (R Z5471 u62 62) u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2073,Z6270,Z2073,Z2073⟩,⟨(R u57 Z2921 57),Z7204,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R Z4526 u103 103),Z281,Z281⟩,⟨Z1339,Z5573,Z1339,Z1339⟩,⟨Z2273,(R (R Z6565 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R Z3207 u110 110) u128 128),Z7423,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5218 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u78 Z1536 78),(R Z5742 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R (R Z7651 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),Z5336,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z5868 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R (R Z7802 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4280,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z5497 u62 62),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u121 Z2125 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4576 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1381,(R Z5665 u106 106),Z1381,Z1381⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨Z3325,(R (R Z7458 u31 31) u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z581 68),(R Z5254 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5772 u62 62) u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2613,(R (R Z6916 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3616,(R (R Z7687 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R Z911 u86 86),(R Z5367 u103 103),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1903 117),(R Z6014 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7074,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,⟨Z3789,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4356,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),(R (R Z5532 u103 103) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7298 u31 31),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u1 Z395 1),Z4652,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5685 u62 62),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2433,(R Z6727 u110 110),Z2433,Z2433⟩,⟨Z3380,(R (R Z7483 u47 47) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z644,(R Z5288 u87 87),Z644,Z644⟩,⟨Z1738,Z5801,Z1738,Z1738⟩,⟨(R u60 Z2668 60),Z6941,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3683,(R (R Z7722 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨Z970,Z5389,Z970,Z970⟩,⟨Z1951,(R Z6090 u47 47),Z1951,Z1951⟩,⟨(R u53 Z2818 53),Z7129,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z5429 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,Z6178,Z2033,Z2033⟩,⟨Z2898,(R (R Z7187 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z208 65),Z4486,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1320,Z5559,Z1320,Z1320⟩,⟨Z2238,Z6515,Z2238,Z2238⟩,⟨(R u60 Z3076 60),(R (R Z7387 u64 64) u128 128),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u78 Z478 78),(R Z5194 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1495,(R (R Z5713 u103 103) u106 106),Z1495,Z1495⟩,⟨Z2498,(R (R Z6828 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3530,(R (R Z7587 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z707 15),Z5320,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3727,(R (R Z7773 u31 31) u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4250 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1101 22),Z5476,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2079 u103 103),Z6294,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2928 57),(R Z7235 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4547 u62 62) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1363 u31 31),(R Z5579 u62 62),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6590 u31 31) u47 47),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7431 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5225 u87 87) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5755 u106 106),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2582,Z6886,Z2582,Z2582⟩,⟨Z3575,Z7661,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R Z5353 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3761,(R (R (R Z7814 u64 64) u110 110) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4288,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5504 u62 62),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2137,Z6374,Z2137,Z2137⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7277 u64 64) u128 128),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z366 68),Z4596,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1388,(R (R Z5670 u62 62) u106 106),Z1388,Z1388⟩,⟨(R Z2345 u110 110),(R Z6674 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,(R Z7464 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5266 u62 62) u87 87) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R (R Z5777 u62 62) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6924,Z2639,Z2639⟩,⟨Z3620,(R Z7693 u110 110),Z3620,Z3620⟩⟩,⟨⟨(R Z916 u86 86),(R Z5372 u103 103),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),Z6030,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3801,(R Z7844 u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4380 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),(R Z5538 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6462,Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z7302,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4667 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1423,Z5689,Z1423,Z1423⟩,⟨(R Z2450 u79 79),(R (R Z6747 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z680 78),(R Z5294 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,(R Z5809 u62 62),Z1761,Z1761⟩,⟨Z2679,Z6949,Z2679,Z2679⟩,⟨Z3691,(R (R (R Z7729 u64 64) u110 110) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z980 4),Z5393,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6102,Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5448,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2052,Z6210,Z2052,Z2052⟩,⟨(R Z2907 u128 128),Z7192,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4505 u62 62),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1329,(R Z5564 u62 62),Z1329,Z1329⟩,⟨Z2242,(R (R Z6530 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z5200 u87 87),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1499,(R Z5724 u103 103),Z1499,Z1499⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3538,(R (R (R Z7629 u64 64) u110 110) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5326,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1828 4),(R Z5845 u62 62),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R Z7012 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3735,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4260,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1153 u31 31),Z5484,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7244 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4556 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1370,(R Z5586 u62 62),Z1370,Z1370⟩,⟨Z2295,(R Z6614 u110 110),Z2295,Z2295⟩,⟨(R (R Z3237 u31 31) u47 47),Z7439,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5229 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1617 32),(R Z5760 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2600,Z6905,Z2600,Z2600⟩,⟨Z3591,(R (R Z7672 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z859,Z5357,Z859,Z859⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z7042,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,(R (R Z7826 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4308 u62 62),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1235,Z5523,Z1235,Z1235⟩,⟨Z2149,Z6394,Z2149,Z2149⟩,⟨(R u57 Z2956 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4608,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1392,Z5674,Z1392,Z1392⟩,⟨Z2350,(R (R Z6686 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3352,(R (R Z7473 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z5273 u87 87) u106 106),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5784 u62 62) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6929 u47 47),Z2659,Z2659⟩,⟨Z3642,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z945,(R Z5376 u106 106),Z945,Z945⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u117 Z2785 117),Z7110,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3823,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4396,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,(R Z5544 u106 106),Z1288,Z1288⟩,⟨Z2222,(R Z6478 u110 110),Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R (R Z7342 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4680,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5694,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2454,(R (R Z6763 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3425,Z7516,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z686 78),(R Z5299 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨Z2689,(R Z6973 u31 31),Z2689,Z2689⟩,⟨Z3708,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨(R u4 Z987 4),Z5399,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1972 u110 110),Z6118,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2859,(R (R Z7166 u64 64) u128 128),Z2859,Z2859⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4222 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1077 22),(R Z5460 u103 103),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2068,Z6234,Z2068,Z2068⟩,⟨(R Z2911 u128 128),Z7196,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z4510,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1335,Z5568,Z1335,Z1335⟩,⟨(R u60 Z2250 60),Z6550,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7401,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z529,(R Z5207 u87 87),Z529,Z529⟩,⟨(R u22 Z1505 22),(R (R Z5736 u62 62) u103 103),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3543,(R (R Z7642 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5332,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1836 4),(R Z5858 u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z7023 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3741,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4272 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5492 u62 62),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u57 Z2099 57),Z6330,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2937 121),(R Z7254 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4567 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,(R Z5658 u103 103),Z1375,Z1375⟩,⟨Z2320,(R Z6638 u110 110),Z2320,Z2320⟩,⟨(R Z3259 u128 128),Z7448,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5234 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5766 u62 62) u106 106),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2608,Z6910,Z2608,Z2608⟩,⟨Z3596,(R Z7679 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z892,Z5362,Z892,Z892⟩,⟨(R u53 Z1879 53),Z5998,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3783,(R (R Z7832 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4332 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),Z5527,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,Z6422,Z2159,Z2159⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z384,Z4632,Z384,Z384⟩,⟨(R u60 Z1398 60),Z5679,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R (R Z2372 u14 14) u62 62),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,⟨Z3359,(R Z7479 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z632 78),(R Z5281 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,(R Z5794 u62 62),Z1729,Z1729⟩,⟨Z2663,(R Z6937 u31 31),Z2663,Z2663⟩,⟨Z3675,(R (R Z7711 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R Z966 u87 87),(R Z5381 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1939,Z6074,Z1939,Z1939⟩,⟨(R u53 Z2808 53),Z7122,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3829⟩⟩,⟨⟨⟨Z175,(R Z4414 u62 62),Z175,Z175⟩,⟨Z1302,(R (R Z5549 u62 62) u106 106),Z1302,Z1302⟩,⟨Z2228,(R (R Z6492 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z3040 121),(R Z7365 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4694,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u31 31),(R Z5700 u62 62),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2472,Z6787,Z2472,Z2472⟩,⟨Z3465,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5305 u62 62) u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1789,Z5824,Z1789,Z1789⟩,⟨Z2704,Z6982,Z2704,Z2704⟩,⟨Z3716,(R (R Z7753 u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5406 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1976 u110 110),Z6142,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2881 u64 64),Z7176,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5424,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),(R (R Z6166 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2892,Z7182,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z202 65),Z4477,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1316,Z5554,Z1316,Z1316⟩,⟨Z2235,Z6510,Z2235,Z2235⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7380 u47 47),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4730 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1485,(R (R Z5710 u103 103) u106 106),Z1485,Z1485⟩,⟨Z2485,Z6821,Z2485,Z2485⟩,⟨Z3505,(R (R Z7566 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5317 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1815,Z5834,Z1815,Z1815⟩,⟨(R Z2716 u124 124),(R Z6992 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3724,(R (R (R Z7765 u64 64) u110 110) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1093 22),(R Z5472 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2076,Z6274,Z2076,Z2076⟩,⟨(R u57 Z2922 57),Z7205,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4536 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1340,(R Z5575 u62 62),Z1340,Z1340⟩,⟨Z2275,(R (R Z6566 u64 64) u128 128),Z2275,Z2275⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7425 u31 31),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5220 u62 62) u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u78 Z1545 78),(R (R Z5745 u62 62) u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2560,(R (R Z6883 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3570,(R Z7655 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R Z5338 u62 62),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1853 68),(R Z5871 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R (R Z7031 u47 47) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3758,(R (R Z7807 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4282,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1200 32),Z5498,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R Z7268 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4582 u62 62) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1384,(R Z5666 u106 106),Z1384,Z1384⟩,⟨Z2339,(R Z6658 u110 110),Z2339,Z2339⟩,⟨Z3327,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5256 u62 62) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5773 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2623,Z6920,Z2623,Z2623⟩,⟨Z3617,(R Z7688 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R Z913 u86 86),(R Z5368 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1905 117),(R Z6018 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7077,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3791,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4362 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),(R Z5535 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),(R (R Z6446 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7299,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4656,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5686,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2439,(R Z6728 u47 47),Z2439,Z2439⟩,⟨Z3412,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z645,(R (R Z5290 u62 62) u87 87),Z645,Z645⟩,⟨Z1744,Z5802,Z1744,Z1744⟩,⟨Z2670,(R Z6942 u110 110),Z2670,Z2670⟩,⟨Z3684,(R Z7723 u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u4 Z973 4),Z5390,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z7131,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5444 u106 106),Z1023,Z1023⟩,⟨Z2038,Z6186,Z2038,Z2038⟩,⟨Z2901,Z7188,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z212 65),Z4488,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1326,Z5560,Z1326,Z1326⟩,⟨Z2239,(R Z6517 u110 110),Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7389 u47 47),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5196 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1496,(R (R (R Z5715 u62 62) u103 103) u106 106),Z1496,Z1496⟩,⟨(R (R Z2501 u110 110) u128 128),Z6831,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3531,(R (R Z7596 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z710 15),Z5321,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1822 4),(R Z5841 u62 62),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z7004 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4252 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z5477,Z1135,Z1135⟩,⟨(R Z2080 u103 103),Z6298,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4548 u62 62) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1364 u31 31),Z5580,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z6597 u31 31) u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5226 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5756 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2585,Z6891,Z2585,Z2585⟩,⟨Z3577,Z7662,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),Z5354,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z5966,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3762,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5505,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2138,Z6378,Z2138,Z2138⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7279 u110 110),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z367 68),Z4599,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1389,(R Z5671 u106 106),Z1389,Z1389⟩,⟨(R Z2346 u110 110),(R Z6678 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3339,(R Z7465 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5268 u87 87) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),(R Z5778 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6925,Z2645,Z2645⟩,⟨Z3635,(R Z7694 u47 47),Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5373 u106 106),Z917,Z917⟩,⟨(R Z1919 u103 103),Z6034,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2781 117),Z7084,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3803,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4382 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R (R Z5540 u62 62) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6466,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z7303 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4668 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5691 u62 62),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6749,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3420,Z7502,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5296 u62 62) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1762 u106 106),(R Z5812 u62 62),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2680 60),(R (R Z6958 u64 64) u128 128),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3692,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z982 4),(R Z5395 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z6106,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4198 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5450,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2053,(R Z6218 u110 110),Z2053,Z2053⟩,⟨Z2908,(R Z7193 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z219 65),(R Z4506 u62 62),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1330,Z5565,Z1330,Z1330⟩,⟨Z2243,(R (R Z6531 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5201 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1500,(R Z5726 u103 103),Z1500,Z1500⟩,⟨(R Z2505 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3539,Z7633,Z3539,Z3539⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5328,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5848 u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z7013 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3737,(R (R Z7788 u31 31) u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4266,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1154 u31 31),(R Z5486 u62 62),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2086 57),Z6318,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7245 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4560 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1372,(R (R Z5653 u103 103) u106 106),Z1372,Z1372⟩,⟨(R Z2316 u47 47),(R (R Z6626 u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3256,(R Z7441 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z561 4),(R Z5230 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1618 32),(R Z5761 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2601,Z6906,Z2601,Z2601⟩,⟨Z3593,Z7673,Z3593,Z3593⟩⟩,⟨⟨Z864,Z5358,Z864,Z864⟩,⟨Z1865,Z5982,Z1865,Z1865⟩,⟨(R u117 Z2749 117),Z7043,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,(R (R Z7827 u47 47) u110 110),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4310,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1239 57),Z5524,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R (R Z6398 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R (R Z7287 u47 47) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4613 u62 62),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1393,Z5675,Z1393,Z1393⟩,⟨Z2353,(R (R Z6687 u64 64) u128 128),Z2353,Z2353⟩,⟨Z3353,(R Z7475 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z5275 u62 62) u87 87) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u65 Z1703 65),(R Z5785 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R (R Z6931 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3649,Z7706,Z3649,Z3649⟩⟩,⟨⟨Z952,(R Z5377 u106 106),Z952,Z952⟩,⟨Z1933,Z6054,Z1933,Z1933⟩,⟨(R u117 Z2787 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3826,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4398,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1290,(R Z5545 u106 106),Z1290,Z1290⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7349 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4686 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5696 u62 62),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2465,(R Z6775 u110 110),Z2465,Z2465⟩,⟨Z3430,(R (R Z7521 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5301 u62 62) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1776,Z5819,Z1776,Z1776⟩,⟨Z2693,Z6976,Z2693,Z2693⟩,⟨Z3710,(R Z7744 u110 110),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z989 4),(R Z5401 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,Z6122,Z1973,Z1973⟩,⟨Z2865,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2865,Z2865⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4226 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1082 22),(R (R Z5462 u62 62) u103 103),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2070,Z6238,Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R Z7198 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4511,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1336,(R Z5570 u62 62),Z1336,Z1336⟩,⟨(R u60 Z2252 60),(R Z6554 u110 110),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7402 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z535,(R Z5208 u87 87),Z535,Z535⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5737 u103 103),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3560,(R Z7643 u31 31),Z3560,Z3560⟩⟩,⟨⟨(R u78 Z797 78),Z5333,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1837 4),Z5859,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3743,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z88,(R Z4274 u106 106),Z88,Z88⟩,⟨(R u22 Z1186 22),Z5493,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u57 Z2102 57),(R Z6334 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4568 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,(R Z5659 u103 103),Z1377,Z1377⟩,⟨(R Z2321 u47 47),(R Z6642 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3260 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5248 u87 87) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5768 u106 106),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2609,Z6911,Z2609,Z2609⟩,⟨Z3613,(R (R Z7681 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z894,(R (R Z5363 u103 103) u106 106),Z894,Z894⟩,⟨(R u53 Z1885 53),Z6002,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z7068,Z2753,Z2753⟩,⟨Z3784,(R Z7834 u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4336,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1256,Z5528,Z1256,Z1256⟩,⟨Z2160,Z6426,Z2160,Z2160⟩,⟨Z2999,(R (R Z7292 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z387,(R Z4641 u62 62),Z387,Z387⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5680,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2374 u14 14) u62 62),(R Z6702 u47 47),(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,⟨Z3373,(R Z7480 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5283 u62 62) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,Z5796,Z1734,Z1734⟩,⟨Z2665,Z6938,Z2665,Z2665⟩,⟨Z3677,(R (R Z7717 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z967,Z5382,Z967,Z967⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z7123,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4416 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,(R Z5550 u106 106),Z1305,Z1305⟩,⟨Z2230,Z6493,Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R (R Z7367 u31 31) u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z436,Z4696,Z436,Z436⟩,⟨(R Z1471 u31 31),(R Z5703 u62 62),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6789 u110 110),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3467,Z7541,Z3467,Z3467⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5308 u62 62) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1799,(R Z5826 u62 62),Z1799,Z1799⟩,⟨Z2705,(R Z6983 u31 31),Z2705,Z2705⟩,⟨Z3718,(R Z7755 u110 110),Z3718,Z3718⟩⟩,⟨⟨(R u68 Z1004 68),Z5407,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z7177,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z5425,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z6170,Z2030,Z2030⟩,⟨Z2895,(R Z7184 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z206 65),Z4478,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1317,Z5555,Z1317,Z1317⟩,⟨Z2236,Z6513,Z2236,Z2236⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7382 u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4732 u62 62),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1487,(R (R Z5711 u103 103) u106 106),Z1487,Z1487⟩,⟨Z2487,Z6823,Z2487,Z2487⟩,⟨Z3527,(R (R Z7577 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5318,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1816 u103 103),(R Z5837 u62 62),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2717 u124 124),Z6993,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3725,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4246 u62 62) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1098 22),Z5474,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z2077 u103 103),(R Z6278 u110 110),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2926 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4540 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1341,Z5576,Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6568 u64 64) u128 128),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3209 u110 110),Z7428,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z546,(R Z5223 u87 87),Z546,Z546⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5748 u62 62) u103 103),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2576,Z6884,Z2576,Z2576⟩,⟨Z3572,(R (R Z7656 u31 31) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z5339,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z5954,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3759,(R Z7809 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4284,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5499,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z7269 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4584 u62 62) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1386,(R Z5667 u106 106),Z1386,Z1386⟩,⟨(R Z2342 u110 110),Z6666,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,Z7462,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),(R Z5257 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,(R Z5774 u106 106),Z1659,Z1659⟩,⟨Z2634,Z6921,Z2634,Z2634⟩,⟨Z3618,Z7691,Z3618,Z3618⟩⟩,⟨⟨Z914,(R Z5369 u103 103),Z914,Z914⟩,⟨(R u117 Z1907 117),Z6022,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7078 u110 110),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3792,(R (R Z7842 u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4364 u62 62),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),(R Z5536 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u47 47),Z6450,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),Z7300,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4665 u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5687,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R Z2448 u103 103),(R (R Z6730 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3413,(R Z7486 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z651 u79 79),(R Z5291 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1750,(R Z5805 u62 62),Z1750,Z1750⟩,⟨(R u60 Z2671 60),(R Z6943 u47 47),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3686,(R (R Z7726 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨(R u4 Z976 4),Z5391,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,(R (R Z6098 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7132,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z5445,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2044,Z6194,Z2044,Z2044⟩,⟨Z2904,Z7190,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z213 65),Z4496,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1327,Z5561,Z1327,Z1327⟩,⟨Z2240,(R Z6518 u110 110),Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7391 u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z493,(R (R Z5197 u87 87) u103 103),Z493,Z493⟩,⟨Z1497,(R Z5718 u103 103),Z1497,Z1497⟩,⟨(R Z2502 u110 110),Z6833,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3534,(R (R Z7617 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z716 15),Z5323,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1825 4),Z5842,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3732,(R (R Z7779 u31 31) u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4254,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1151 u31 31),(R Z5479 u62 62),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2081 u103 103),Z6302,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2930 121),Z7238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4552 u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1366 u31 31),(R Z5582 u62 62),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2293 u124 124),(R (R (R Z6600 u31 31) u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7434,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5227 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5757 u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2598,(R Z6898 u47 47),Z2598,Z2598⟩,⟨Z3579,(R Z7663 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z5355,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z5970,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z7037,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3763,(R (R Z7817 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4298,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5508 u62 62),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2140,Z6382,Z2140,Z2140⟩,⟨(R u57 Z2954 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4600,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1390,Z5672,Z1390,Z1390⟩,⟨Z2347,Z6682,Z2347,Z2347⟩,⟨Z3341,(R (R Z7467 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5269 u87 87) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1694 65),(R Z5779 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,⟨Z3637,(R (R Z7696 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z935,(R Z5374 u106 106),Z935,Z935⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z7089,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3806,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4384 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R Z5542 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6470,Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R Z7304 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4676,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5692,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6760 u110 110),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3422,(R Z7508 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),(R Z5297 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1763 u106 106),Z5813,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2681 60),Z6964,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3696,(R (R Z7732 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z984 4),Z5396,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,Z6110,Z1969,Z1969⟩,⟨(R u117 Z2834 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4206 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z5452 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,(R Z6222 u47 47),Z2056,Z2056⟩,⟨(R Z2909 u128 128),Z7194,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z225,(R Z4508 u62 62),Z225,Z225⟩,⟨Z1332,Z5566,Z1332,Z1332⟩,⟨(R u60 Z2245 60),(R Z6534 u31 31),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R Z5204 u87 87),Z517,Z517⟩,⟨(R u32 Z1501 32),(R (R Z5730 u62 62) u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z6855 u31 31) u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3540,(R Z7634 u31 31),Z3540,Z3540⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5329 u103 103),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1833 4),(R Z5852 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3738,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4270 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1155 u31 31),Z5488,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4562 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1373,(R Z5654 u103 103),Z1373,Z1373⟩,⟨(R Z2318 u47 47),Z6630,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3257,(R (R Z7443 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z563 4),(R Z5231 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1620 32),(R Z5762 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2602,(R Z6908 u31 31),Z2602,Z2602⟩,⟨Z3594,(R Z7674 u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u22 Z882 22),Z5359,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7050 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3780,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4312,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z6402,Z2154,Z2154⟩,⟨(R u121 Z2979 121),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4616 u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5676,Z1394,Z1394⟩,⟨Z2359,(R (R Z6690 u47 47) u110 110),Z2359,Z2359⟩,⟨Z3355,(R Z7476 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5276 u87 87) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,(R (R Z5788 u62 62) u106 106),Z1706,Z1706⟩,⟨Z2661,Z6934,Z2661,Z2661⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩,⟨⟨Z958,(R Z5378 u106 106),Z958,Z958⟩,⟨Z1935,Z6058,Z1935,Z1935⟩,⟨Z2806,(R Z7119 u31 31),Z2806,Z2806⟩,⟨Z3827,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4400,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1299,(R Z5546 u106 106),Z1299,Z1299⟩,⟨Z2225,(R (R Z6489 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z3038 121),(R (R Z7352 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4688 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5697,Z1447,Z1447⟩,⟨Z2467,(R Z6784 u31 31),Z2467,Z2467⟩,⟨Z3460,Z7525,Z3460,Z3460⟩⟩,⟨⟨(R u78 Z690 78),(R Z5302 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1782,(R Z5821 u62 62),Z1782,Z1782⟩,⟨Z2698,(R Z6979 u47 47),Z2698,Z2698⟩,⟨Z3712,(R (R Z7747 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨(R u4 Z990 4),Z5402,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1974 u110 110),Z6126,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2878,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2878,Z2878⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4230 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1087 22),(R Z5467 u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2071,Z6246,Z2071,Z2071⟩,⟨(R u57 Z2916 57),(R Z7199 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4512,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1337,Z5571,Z1337,Z1337⟩,⟨(R u60 Z2254 60),(R Z6558 u47 47),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7418,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z5215 u87 87),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1532 78),(R Z5739 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,Z7647,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z799 78),Z5334,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1838 4),(R Z5862 u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R Z7027 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3746,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),Z5494,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2121 121),(R Z6338 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7260 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4572 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1378,(R (R Z5661 u62 62) u103 103),Z1378,Z1378⟩,⟨Z2332,Z6646,Z2332,Z2332⟩,⟨(R Z3261 u128 128),(R Z7456 u31 31),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5249 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5769 u106 106),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2610,(R Z6913 u110 110),Z2610,Z2610⟩,⟨Z3614,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z899,(R Z5365 u103 103),Z899,Z899⟩,⟨(R u53 Z1888 53),Z6006,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z7071,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3786,(R (R Z7836 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4346,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),(R Z5530 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,Z6430,Z2161,Z2161⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7295,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4643 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 Z1403 60),Z5681,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2428,(R (R Z6710 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z634 78),(R Z5285 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,Z5798,Z1735,Z1735⟩,⟨Z2666,Z6939,Z2666,Z2666⟩,⟨Z3680,(R Z7719 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R Z968 u87 87),Z5383,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1945,Z6082,Z1945,Z1945⟩,⟨(R u53 Z2810 53),(R Z7124 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4418,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1310,Z5551,Z1310,Z1310⟩,⟨Z2232,Z6494,Z2232,Z2232⟩,⟨(R u60 Z3060 60),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z440,(R Z4704 u62 62),Z440,Z440⟩,⟨Z1472,Z5704,Z1472,Z1472⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6790 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3489,(R (R Z7551 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5309 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1805,Z5827,Z1805,Z1805⟩,⟨(R Z2713 u124 124),(R Z6988 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3719,(R (R Z7758 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5410 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u47 47),Z6150,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2884 u64 64),(R Z7179 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32397 ok32397)
