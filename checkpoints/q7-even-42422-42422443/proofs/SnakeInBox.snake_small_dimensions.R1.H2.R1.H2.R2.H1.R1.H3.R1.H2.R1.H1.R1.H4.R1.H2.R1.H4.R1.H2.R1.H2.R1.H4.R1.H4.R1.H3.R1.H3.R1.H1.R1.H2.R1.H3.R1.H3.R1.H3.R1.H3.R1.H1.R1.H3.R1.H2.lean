import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32528 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1008905281637974068) (lf 120959030247484) (lf 286725)) (node (lf 2751782949) (lf 8264979113515059462196) (lf 2751782949) (lf 2751782949)) (node (lf 14966988943) (lf 1022425976460066828) (lf 14966988943) (lf 14966988943)) (node (lf 17114718439) (lf 7231844330904412749838) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 1135024762768031830) (lf 13624270987) (lf 13624270987)) (node (lf 3557187619) (lf 1008923970718318646) (lf 3557187619) (lf 3557187619)) (node (lf 135804653084887) (lf 1022418281220735008) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 990888684977258516) (lf 2089087) (lf 2089087))) (node (node (lf 5838921751) (lf 963864884029079596) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1144016568390189114) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338139) (lf 124809335324742) (lf 6510338139) (lf 6510338139)) (node (lf 3309881) (lf 8191291199919214952470) (lf 3309881) (lf 3309881))) (node (node (lf 6375858209) (lf 1144013269854748718) (lf 6375858209) (lf 6375858209)) (node (lf 14430036163) (lf 9371927891819419615318) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846534) (lf 6789194529629104635916) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3482023) (lf 882793492458733600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 112159112134710) (lf 7969930296323065118788) (lf 1597603)) (node (lf 1400875) (lf 1144013269855010868) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 1022424877082640398) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 120955809005582) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 123153356161029) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 125352379449398) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1022435873675477028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072801) (lf 8191291198819703324692) (lf 2072801) (lf 2072801))) (node (node (lf 5972959257) (lf 918828887621337132) (lf 5972959257) (lf 5972959257)) (node (lf 4228341815) (lf 8486484170782192386124) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 990869992742436876) (lf 17114587351) (lf 17114587351)) (node (lf 3375437) (lf 7969732114849716273178) (lf 3375437) (lf 3375437))) (node (node (lf 1318945) (lf 102262634922030) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8412724223781565628506) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 990896381021896716) (lf 893027) (lf 893027)) (node (lf 3391869) (lf 6789194542823244169252) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 1135009369605242938) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 8486529193584326639668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 990874391325884436) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 126452763656294) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 981886979388637242) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374549144) (lf 1022435874480783408) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 720658407778156566) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 8486466138791496826924) (lf 6107389979) (lf 6107389979)) (node (lf 12416589985) (lf 981902372551442516) (lf 12416589985) (lf 12416589985)) (node (lf 15101321425) (lf 6124994649384040972300) (lf 15101321425) (lf 15101321425)) (node (lf 3490135) (lf 7674701303260138422298) (lf 3490135) (lf 3490135))) (node (node (lf 55528357437477) (lf 1008923970718318638) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663115) (lf 1026943868396666976) (lf 1663115) (lf 1663115)) (node (lf 2056431) (lf 7674512145478718750734) (lf 2056431) (lf 2056431)) (node (lf 837764097616855084) (lf 6789194543922755797030) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 1253509) (lf 8053751813) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 1135009369000722486) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531270608053633044) (lf 1022439171270885398) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1024123) (lf 7969714097152671875092) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 94561624244268) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 981886981401952314) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 124809065988156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506477) (lf 828744798835245078) (lf 3506477) (lf 3506477))) (node (node (lf 4093911061) (lf 9371972904725949218860) (lf 4093911061) (lf 4093911061)) (node (lf 97926090784102505085681668) (lf 1135030259721961556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 6125039685380314759180) (lf 843875) (lf 843875)) (node (lf 3490145) (lf 990883188224344096) (lf 3490145) (lf 3490145))) (node (node (lf 8412526040113556504708) (lf 125352379449390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 9372081023002843512934) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 5903651735997144842254) (lf 8389501005) (lf 8389501005)) (node (lf 117656804573230) (lf 972874282441343024) (lf 117656804573230) (lf 117656804573230))))) (node (node (node (node (lf 1204357) (lf 1035926879268028468) (lf 120960238354492) (lf 1204357)) (node (lf 3288670245) (lf 9371783757939645825076) (lf 3288670245) (lf 3288670245)) (node (lf 14966939791) (lf 120955675107340) (lf 14966939791) (lf 14966939791)) (node (lf 7315529777) (lf 990879888481452046) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155085) (lf 1144031961552699399) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 1144031961552699446) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 1022431475360464928) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093884496544365527102) (lf 7674674278363839266836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963853893275631750) (lf 1035922479140749356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124085) (lf 1026932871938080844) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 124809335406672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 6125039693076896153626) (lf 3473723) (lf 3473723))) (node (node (lf 4228079631) (lf 117653515976750) (lf 4228079631) (lf 4228079631)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 7969786150348663422988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 999887084515196960) (lf 3391859) (lf 3391859)))) (node (node (node (lf 303109) (lf 123151745204229) (lf 999920077514719312) (lf 303109)) (node (lf 11611234467) (lf 9298122882434240004148) (lf 11611234467) (lf 11611234467)) (node (lf 6510223377) (lf 124809334865934) (lf 6510223377) (lf 6510223377)) (node (lf 2023635) (lf 990896381156114446) (lf 2023635) (lf 2023635))) (node (node (lf 79174434898054) (lf 1135030260460388448) (lf 79174434898054) (lf 79174434898054)) (node (lf 11363464594523139899412) (lf 1144040757645852726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526963769431) (lf 124805710315558) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 6125012669280108625942) (lf 3293443) (lf 3293443))) (node (node (lf 12416393367) (lf 918828890037256236) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1008918474770874444) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 6051198665889813790732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 7674638252865355120666) (lf 3211601) (lf 3211601))) (node (node (lf 6509830161) (lf 963882476215304238) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 8191237151226128269324) (lf 909387) (lf 909387)) (node (lf 3506557) (lf 8191147092427720228900) (lf 3506557) (lf 3506557)))) (node (node (node (lf 204805) (lf 1008918475777507404) (lf 204805) (lf 204805)) (node (lf 95119232770189) (lf 9298194940028278063156) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 120956211978260) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 693635710502256660) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1144040757645852677) (lf 10805715085) (lf 10805715085)) (node (lf 65425170178103) (lf 102262635135034) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765696389844703002698) (lf 1022424879901212728) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3359007) (lf 7674566193072293806102) (lf 3359007) (lf 3359007))) (node (node (lf 102264984453258) (lf 8265123224305089069100) (lf 102264984453258) (lf 102264984453258)) (node (lf 104465954111648) (lf 117655797940308) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305049) (lf 7969669056758351577100) (lf 15101305049) (lf 15101305049)) (node (lf 3342681) (lf 7969930273233320935450) (lf 3342681) (lf 3342681))) (node (node (lf 88255274414891845003001860) (lf 1144031961552699438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 9298194964217533874272) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 5903633721598635327502) (lf 1859755) (lf 1859755)) (node (lf 94566053412869) (lf 828753594928267302) (lf 94566053412869) (lf 94566053412869)))) (node (node (node (lf 1384593) (lf 981902375437156438) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1008918473160097846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 1022413882771505178) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 738671706776043540) (lf 2072827) (lf 2072827))) (node (node (lf 14161240211) (lf 1135001672419229740) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 8486511182484352008250) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709890977997) (lf 1022424880303865918) (lf 123709890977997) (lf 123709890977997)) (node (lf 3244337) (lf 8191183113528157863958) (lf 3244337) (lf 3244337))) (node (node (lf 1279055281669750804) (lf 1135001672419835948) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 125907840311491) (lf 1135032458745249876) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747)) (node (lf 3457381) (lf 7010555469509138186272) (lf 3457381) (lf 3457381))) (node (node (lf 30239724199971) (lf 1135033558256893998) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793800333) (lf 1022395190134030348) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 7010456380421731205134) (lf 15906676941) (lf 15906676941)) (node (lf 126450682675205) (lf 8191210149419573297200) (lf 126450682675205) (lf 126450682675205))))) (node (node (node (node (lf 1204359) (lf 98965107179572) (lf 122060555403324) (lf 1204359)) (node (lf 401449) (lf 918833288083767348) (lf 401449) (lf 401449)) (node (lf 16040845455) (lf 1022399588314824718) (lf 16040845455) (lf 16040845455)) (node (lf 974931) (lf 7010555459613533536270) (lf 974931) (lf 974931))) (node (node (lf 5167751181) (lf 119854821228549) (lf 5167751181) (lf 5167751181)) (node (lf 12550824099) (lf 119854821228598) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 124809335013408) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783935) (lf 936830091722719252) (lf 17114783935) (lf 17114783935))) (node (node (lf 1677910037) (lf 837764094328520748) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 1144026463994544204) (lf 8389107771) (lf 8389107771)) (node (lf 123710025195735) (lf 999917871176597592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935))) (node (node (lf 6375530511) (lf 8053506094) (lf 6375530511) (lf 6375530511)) (node (lf 5973286983) (lf 9298185951520720978006) (lf 5973286983) (lf 5973286983)) (node (lf 843849) (lf 7231952416195958210572) (lf 843849) (lf 843849)) (node (lf 3375481) (lf 8191210140623480274976) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1351813) (lf 125351036895239) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 981883682867068980) (lf 12550758539) (lf 12550758539)) (node (lf 15101206729) (lf 1022405086275698708) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 8191327224318187470862) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 918836584202731578) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 124809335062566) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 7231817313704694988822) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 1008900880974118956) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 1026932873280389196) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315872) (lf 666609714691473420) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391829) (lf 828746997858500634) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 117653516222510) (lf 2885984291) (lf 2885984291)) (node (lf 6107521091) (lf 9371972930014716657754) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 990910674673270796) (lf 614443) (lf 614443)) (node (lf 3408255) (lf 936838887815741476) (lf 3408255) (lf 3408255)))) (node (node (node (lf 335889) (lf 1135019265209892940) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 9372080995515052818484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1022413882503069718) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8191048004439824875540) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 138546787581959) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 8412679170193105797178) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 972878682836893752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195173) (lf 747680005542428694) (lf 3195173) (lf 3195173))) (node (node (lf 981886983751221386) (lf 9371927868729675431980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 1026940568519524436) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 6493947545257412608012) (lf 15101304993) (lf 15101304993)) (node (lf 3473755) (lf 8191327230915257237530) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565667) (lf 1135026961187029038) (lf 125905692565667) (lf 125905692565667)) (node (lf 12248998395249496195084) (lf 9372081019704308629600) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 675618013457858574) (lf 1941613) (lf 1941613)) (node (lf 98964972404782) (lf 999890383050080294) (lf 98964972404782) (lf 98964972404782)))) (node (node (node (lf 1646761) (lf 1008923973335646294) (lf 1646761) (lf 1646761)) (node (lf 3288719377) (lf 117653516222518) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038939215151174) (lf 1022425977399590938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 990882087907393556) (lf 2072701) (lf 2072701))) (node (node (lf 5704458261) (lf 7896017206044386557996) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665754) (lf 8486529196882861523002) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155916) (lf 1022439173955239998) (lf 123160135155916) (lf 123160135155916)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869))) (node (node (lf 2214813711) (lf 837768490630152238) (lf 2214813711) (lf 2214813711)) (node (lf 1026930679425286276) (lf 1144040757645852756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820260036) (lf 8191075021639542636556) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309929) (lf 8191147090228696973344) (lf 3309929) (lf 3309929))) (node (node (lf 88859811120682653817520134) (lf 1144052852273938478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 1022405085738827788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 7969687072256372719630) (lf 15906480301) (lf 15906480301)) (node (lf 139646903238702) (lf 8191327243009885143088) (lf 139646903238702) (lf 139646903238702))))) (node (node (node (node (lf 1335435) (lf 1144013269854748679) (lf 8191291221909447508030) (lf 1335435)) (node (lf 12416524455) (lf 1008905279020630068) (lf 12416524455) (lf 12416524455)) (node (lf 1071978771065159822) (lf 1022408384407977998) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 679987) (lf 7010591488410552565774) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 1144034161180262490) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 123153356161078) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 1022418281489170468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 990896381558767636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214797333) (lf 8412553061706957799468) (lf 2214797333) (lf 2214797333)) (node (lf 8389107757) (lf 8486466156383682871372) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 5903597691702104670220) (lf 17114603743) (lf 17114603743)) (node (lf 3162439) (lf 7969714100451206758426) (lf 3162439) (lf 3162439))) (node (node (lf 10551960982613844508694) (lf 963872580610506798) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 663625) (lf 9371981935014948159574) (lf 663625) (lf 663625)) (node (lf 991305) (lf 972854491232043020) (lf 991305) (lf 991305)) (node (lf 3506553) (lf 8191291205416773091360) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 138547391594550) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1022418280415428628) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 675621311992741908) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 8486421110491804434490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 882802290632196144) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 8191048005539336503318) (lf 3260681) (lf 3260681))) (node (node (lf 7969822190145161576596) (lf 1144008871808499756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564857) (lf 9371981929517390020684) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 990873291277369356) (lf 15101321437) (lf 15101321437)) (node (lf 3539285) (lf 936833390257602586) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 126450682986542) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1135026961187274842) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 5903624714399380570126) (lf 2056429) (lf 2056429)) (node (lf 3539327) (lf 7674701308757696561188) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1253511) (lf 119855827861588) (lf 1253511) (lf 1253511)) (node (lf 1062944631225090188) (lf 1008908577555300406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1022431474689376278) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 139647037456504) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 124807723647036) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 792716001816215574) (lf 3309863) (lf 3309863))) (node (node (lf 1812111373) (lf 9371954890327439704108) (lf 1812111373) (lf 1812111373)) (node (lf 8338874188302428700867) (lf 1144034160575987796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 7674539165976971395084) (lf 15101206689) (lf 15101206689)) (node (lf 3375457) (lf 6494001599448057430048) (lf 3375457) (lf 3375457))) (node (node (lf 125906229502117) (lf 123153356161070) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 1144039658134372452) (lf 114912724082829) (lf 114912724082829)) (node (lf 892973) (lf 7674521152677973508110) (lf 892973) (lf 892973)) (node (lf 112159246352430) (lf 8191327237512327004198) (lf 112159246352430) (lf 112159246352430)))) (node (node (node (lf 11476770955) (lf 1035945571099918422) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 126450682986550) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038389123694614) (lf 124809334964250) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065690684) (lf 792714902304587796) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83572884127876) (lf 9297969755648862617644) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 1035930176930496570) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 1022435875822960708) (lf 138553499295948) (lf 138553499295948)) (node (lf 3473719) (lf 990900779739562006) (lf 3473719) (lf 3473719))) (node (node (lf 4228128791) (lf 1008905279020367918) (lf 4228128791) (lf 4228128791)) (node (lf 12027664485213765386246) (lf 8265123247394833252438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074083391570215076) (lf 8191093036038052151308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3285391) (lf 7969822190140798730272) (lf 3285391) (lf 3285391))) (node (node (lf 1035920284480454790) (lf 1026919677798301748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027415695) (lf 1022418279878557708) (lf 14027415695) (lf 14027415695)) (node (lf 909359) (lf 6493974567954688507918) (lf 909359) (lf 909359)) (node (lf 918833288956182580) (lf 8191210153817619808312) (lf 918833288956182580) (lf 918833288956182580)))))) (node (node (node (node (node (lf 548869) (lf 1026919680013271092) (lf 999903577189630012) (lf 548869)) (node (lf 3288670247) (lf 8486340042399976734772) (lf 3288670247) (lf 3288670247)) (node (lf 16040730767) (lf 1022431474018287628) (lf 16040730767) (lf 16040730767)) (node (lf 1958119) (lf 7305631307199385174030) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 1135024762902249558) (lf 11476885643) (lf 11476885643)) (node (lf 3557187603) (lf 1026938369496236086) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881943) (lf 124805307662368) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529118) (lf 8191147083631627206676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546404981246148614) (lf 981879282806997036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 9372080998813587701818) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701911) (lf 1022439174492110918) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 990910675344359446) (lf 3359035) (lf 3359035))) (node (node (lf 1812127759) (lf 102258474139694) (lf 1812127759) (lf 1812127759)) (node (lf 15503777987) (lf 8412724221582542372950) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 792710504258076684) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506545) (lf 936836688792485920) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 112155286749191) (lf 990910678565584966) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 8043744285419708792884) (lf 3154485291) (lf 3154485291)) (node (lf 6510223437) (lf 1022425976594284558) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 999877188910546958) (lf 2007251) (lf 2007251))) (node (node (lf 3154255887) (lf 123154228772960) (lf 3154255887) (lf 3154255887)) (node (lf 11363464596172608782372) (lf 1135032458745249846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1777753) (lf 1022439172210409508) (lf 1777753) (lf 1777753)) (node (lf 17047716064) (lf 990910675210141716) (lf 17047716064) (lf 17047716064))) (node (node (lf 5973155865) (lf 7896125292435443646508) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 981896877006602316) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479638) (lf 8190993956846249820172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3391821) (lf 7010510430214329516058) (lf 3391821) (lf 3391821))) (node (node (lf 270353) (lf 1135009369000722478) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 8486511200076538052698) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8191210129628363997196) (lf 893003) (lf 893003)) (node (lf 3416479) (lf 792723698397610020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 1144016568860000314) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1026919679140855860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839151171) (lf 1022431474555158548) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 5903651739295679725588) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715087) (lf 1135033558256893957) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 1008908577555513402) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008925627905540248) (lf 124809335144496) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 7010483406417541988374) (lf 3162391) (lf 3162391))) (node (node (lf 6107389979) (lf 963864886311043116) (lf 6107389979) (lf 6107389979)) (node (lf 1515697) (lf 1008923970718318676) (lf 1515697) (lf 1515697)) (node (lf 123710025113761) (lf 6789077436038792790028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178841) (lf 7969849208440028119066) (lf 3178841) (lf 3178841))) (node (node (lf 55528894341157) (lf 1035945568885194798) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 9298185957018279116896) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 990873291411587086) (lf 1958091) (lf 1958091)) (node (lf 94566926155820) (lf 792724797909237798) (lf 94566926155820) (lf 94566926155820)))) (node (node (node (lf 1384581) (lf 138547391594580) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 1144016568389681206) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531272257522401300) (lf 1130525562327777302) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040507) (lf 990879888884105236) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 837764092583591980) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 9298140900131284402234) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 14764761148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522861) (lf 7010591492808599076886) (lf 3522861) (lf 3522861))) (node (node (lf 4093911053) (lf 1035922480349102124) (lf 4093911053) (lf 4093911053)) (node (lf 97926681079912863791333380) (lf 1144037459110920276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8191102054232423186464) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855876) (lf 1135032458745249838) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306960662733) (lf 1144052852273938552) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 6125012664882062114830) (lf 8389500973) (lf 8389500973)) (node (lf 119855693643822) (lf 120958090706992) (lf 119855693643822) (lf 119855693643822))))) (node (node (node (node (lf 1335429) (lf 98964099989509) (lf 999913472794427452) (lf 1335429)) (node (lf 3825541157) (lf 918833285667848244) (lf 3825541157) (lf 3825541157)) (node (lf 16040845511) (lf 124809334849548) (lf 16040845511) (lf 16040845511)) (node (lf 663601) (lf 8191075022739054264334) (lf 663601) (lf 663601))) (node (node (lf 3020005387) (lf 1144031962157006934) (lf 3020005387) (lf 3020005387)) (node (lf 12550840499) (lf 1008926169741606966) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 972865487086747680) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884494345342271550) (lf 990893083023835156) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117657945956486) (lf 94566053494828) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860085) (lf 1035940071327039564) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087639) (lf 1022439175163199568) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491))) (node (node (lf 6375563279) (lf 119852807667758) (lf 6375563279) (lf 6375563279)) (node (lf 1646665) (lf 9371954913417183887446) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 990888684440387596) (lf 843877) (lf 843877)) (node (lf 3424627) (lf 7674701306558673305632) (lf 3424627) (lf 3424627)))) (node (node (node (lf 565253) (lf 123151745204231) (lf 999920078051590232) (lf 565253)) (node (lf 12550774955) (lf 9371909858729212428340) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632368042000) (lf 1022439170734014478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 8191210130727875624974) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1144037459580928096) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 138546787582006) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769429) (lf 1022424878693253158) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 6493947550754970746902) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 9371864818334892130348) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 9298167931624653324364) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 6124985642184786214924) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 7969786158045244817434) (lf 3244369) (lf 3244369))) (node (node (lf 15100813457) (lf 1008918473160097838) (lf 15100813457) (lf 15100813457)) (node (lf 5167996995) (lf 8486529214475047567450) (lf 5167996995) (lf 5167996995)) (node (lf 909355) (lf 7969930265536739541004) (lf 909355) (lf 909355)) (node (lf 3539325) (lf 7010591500505180471332) (lf 3539325) (lf 3539325)))) (node (node (node (lf 335877) (lf 1035940071326973957) (lf 335877) (lf 335877)) (node (lf 97318390243469) (lf 9371981916323250487348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 124809334915092) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7010456383720266088468) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 1144040758250029158) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1144016568389894202) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 1022431476971077688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490079) (lf 7969714098252183502870) (lf 3490079) (lf 3490079))) (node (node (lf 119857170497674) (lf 8412697176895033917484) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 1135024762163740756) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 990874390789013516) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359067) (lf 990906277566218266) (lf 3359067) (lf 3359067))) (node (node (lf 88255274414894044227608580) (lf 1008926169741606958) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 42336231399437) (lf 9371981940512506298464) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 6124994650483552600078) (lf 2056363) (lf 2056363)) (node (lf 94566926450732) (lf 7010591501604692099110) (lf 94566926450732) (lf 94566926450732)))) (node (node (node (lf 1646737) (lf 981902375571374166) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 1035940071326974006) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 7010501419716539875348) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 1144008871808188460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 1008908579166224442) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103322218715) (lf 972881979761164350) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375413) (lf 855766396733718550) (lf 3375413) (lf 3375413))) (node (node (lf 1279055281669750796) (lf 1144008871808794668) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 125907840344261) (lf 1144039658134208596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 7674638256163890004000) (lf 3506533) (lf 3506533))) (node (node (lf 56628540203047) (lf 1144040757645852718) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629901) (lf 1022398488668962828) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 7231817309306648477710) (lf 15906676909) (lf 15906676909)) (node (lf 126452763508782) (lf 990899681972748336) (lf 126452763508782) (lf 126452763508782))))) (node (node (node (node (lf 1335431) (lf 1135006071070359604) (lf 7674728344649111994430) (lf 1335431)) (node (lf 466985) (lf 9371864822732938641460) (lf 466985) (lf 466985)) (node (lf 1071978771065159878) (lf 1022401787338113038) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974899) (lf 7674638246268285353998) (lf 974899) (lf 974899))) (node (node (lf 112709673787531) (lf 119855693889626) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824083) (lf 1144034160575987766) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1022439171941974048) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114718431) (lf 972858889278554132) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214797335) (lf 7896044227642150830124) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 8043744298613848326220) (lf 4094074925) (lf 4094074925)) (node (lf 15101321435) (lf 1022439175700070488) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))) (node (node (lf 6375858199) (lf 138546787041326) (lf 6375858199) (lf 6375858199)) (node (lf 5436416069) (lf 9371972927815693402198) (lf 5436416069) (lf 5436416069)) (node (lf 991333) (lf 7969822179145682452492) (lf 991333) (lf 991333)) (node (lf 3408249) (lf 8191237162221244547104) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1613957) (lf 126450682740741) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 9298140896832749518900) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1022407285298987028) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 999920073085534222) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 828761849185206420) (lf 7896125300132025040954) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769369) (lf 1022418282294476848) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 1026915279752036396) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 9371972922318135263308) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457250336) (lf 7010429357724455305228) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424597) (lf 990893083426488346) (lf 3424597) (lf 3424597))) (node (node (lf 3422855203) (lf 119852807913518) (lf 3422855203) (lf 3422855203)) (node (lf 6107521035) (lf 1035947769116541018) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 8191327223218675843084) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3441023) (lf 972867685371576356) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598033) (lf 1144026464464650316) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 918836583665713206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 981902380672499858) (lf 124804636573718) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 6051252713483388846100) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 139646433427461) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 8486466146488078221370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 124809335210040) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309861) (lf 7010510428015306260502) (lf 3309861) (lf 3309861))) (node (node (lf 2214813717) (lf 8412724198492798189612) (lf 2214813717) (lf 2214813717)) (node (lf 13624713411) (lf 1035947767908483156) (lf 13624713411) (lf 13624713411)) (node (lf 15101272273) (lf 6789095450437302304780) (lf 15101272273) (lf 15101272273)) (node (lf 3490139) (lf 999920073890840602) (lf 3490139) (lf 3490139))) (node (node (lf 125906229436579) (lf 1144034160575987758) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 9298194966416557129828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893029) (lf 7010438366023221690382) (lf 893029) (lf 893029)) (node (lf 8925921326) (lf 990896382766727206) (lf 8925921326) (lf 8925921326)))) (node (node (node (lf 7379454317793767374980) (lf 1026938371845161046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 119852807913526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1022431474957811738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208915598884972) (lf 747678906030800916) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5704687637) (lf 8043591158634331406380) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550600218) (lf 1026922977675739194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295962) (lf 1022425980218163268) (lf 138553499295962) (lf 138553499295962)) (node (lf 3359031) (lf 7969849206241004863510) (lf 3359031) (lf 3359031))) (node (node (lf 4228128795) (lf 918833285130780718) (lf 4228128795) (lf 4228128795)) (node (lf 1026932878448541828) (lf 138546787582036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099008066820260004) (lf 738667308729532428) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359083) (lf 828750296393383968) (lf 3359083) (lf 3359083))) (node (node (lf 127004935774371) (lf 837768490630168628) (lf 127004935774371) (lf 127004935774371)) (node (lf 8707854109071898132620) (lf 1022407284762116108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 990876589946519566) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 139647037456430) (lf 855785088431390776) (lf 139647037456430) (lf 139647037456430))))) (node (node (node (node (lf 1597579) (lf 1144013270459334708) (lf 990910678028714046) (lf 1597579)) (node (lf 11879653541) (lf 1026919677798547508) (lf 11879653541) (lf 11879653541)) (node (lf 1071978771065127054) (lf 1022413881966198798) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13651140118577370775602) (lf 7674674275065304383502) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 918813498284261508) (lf 1026943869403299936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 1135030259721961526) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 124805576097828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114833121) (lf 8191210134026410508308) (lf 17114833121) (lf 17114833121))) (node (node (lf 3825410069) (lf 837764096744439852) (lf 3825410069) (lf 3825410069)) (node (lf 11658900734477227950124) (lf 963882478497087564) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14967070935) (lf 6124958620587021942796) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 990879889286758426) (lf 3211591) (lf 3211591))) (node (node (lf 10551960982613844508686) (lf 981886979388424238) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 729161) (lf 1135024762164019286) (lf 729161) (lf 729161)) (node (lf 991273) (lf 120955674787852) (lf 991273) (lf 991273)) (node (lf 3187075) (lf 990910676015448096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 139647037456438) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 1008905280631341108) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 81370504724500) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 7010438369321756573716) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288604689) (lf 1144039658604183652) (lf 3288604689) (lf 3288604689)) (node (lf 1098977826827436180) (lf 918836586618650682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687688) (lf 1022424879364341808) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293449) (lf 6125039690877872898070) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 8043744281021662281772) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 1135019264605880396) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212065) (lf 8191020978444014092300) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359063) (lf 972862187813437466) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 8053751854) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 1144034160576233562) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 6124985643284297842702) (lf 1941707) (lf 1941707)) (node (lf 94566925844524) (lf 990896382632509476) (lf 94566925844524) (lf 94566925844524)))) (node (node (node (lf 1384583) (lf 123154362794068) (lf 1384583) (lf 1384583)) (node (lf 1062946280693858444) (lf 1026922976333217846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 972859989528608790) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 139654554501334) (lf 720657308266528788) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 8265123232001670463546) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 124807857881148) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 7010555464011580047382) (lf 3375405) (lf 3375405))) (node (node (lf 4093861909) (lf 8486529189186280128556) (lf 4093861909) (lf 4093861909)) (node (lf 1613893) (lf 1026943867054456916) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 7969687071156861091852) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408225) (lf 6789149504627947126816) (lf 3408225) (lf 3408225))) (node (node (lf 6641602578041397330052) (lf 1135030259721961518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849541) (lf 9372081021903331885156) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 7969669057857863204878) (lf 8389501029) (lf 8389501029)) (node (lf 5637521413) (lf 828759092486406192) (lf 5637521413) (lf 5637521413)))) (node (node (node (lf 13624254603) (lf 117655797940229) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8053751862) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1022407286104293408) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549853) (lf 7010555462912068419604) (lf 16980549853) (lf 16980549853))) (node (node (lf 98966046916740) (lf 9371756731943835041836) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911211163) (lf 9298194943326812946490) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 124809335308356) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 8191246163922941165590) (lf 3178809) (lf 3178809))) (node (node (lf 6375612439) (lf 1026919677798285358) (lf 6375612439) (lf 6375612439)) (node (lf 12027736542807803314182) (lf 8412697199984778100822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 747674507984289804) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 990893083829141536) (lf 3375473) (lf 3375473))) (node (node (lf 126455112851590) (lf 98964100005940) (lf 126455112851590) (lf 126455112851590)) (node (lf 14966988999) (lf 124803965485068) (lf 14966988999) (lf 14966988999)) (node (lf 8523735143) (lf 6789122473134578204686) (lf 8523735143) (lf 8523735143)) (node (lf 963869285229969460) (lf 8191291218610912624696) (lf 963869285229969460) (lf 963869285229969460)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798285319) (lf 120959432949820) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 837768494790950964) (lf 3825541159) (lf 3825541159)) (node (lf 14966939847) (lf 972854491970469900) (lf 14966939847) (lf 14966939847)) (node (lf 2089199) (lf 7674566188674247294990) (lf 2089199) (lf 2089199))) (node (node (lf 13624369291) (lf 1144031961552699397) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 117655797940278) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1022424878290599968) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529086) (lf 828743699323617300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118207768879251) (lf 1008900880973873196) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 963882476215369804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338135) (lf 972891875365814352) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 8191327228716233981974) (lf 3391803) (lf 3391803))) (node (node (lf 4228079639) (lf 112155286749230) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 8486511197877514797142) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 7010555458514021908492) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539313) (lf 972865486348320800) (lf 3539313) (lf 3539313)))) (node (node (node (lf 106501) (lf 117656670355510) (lf 990910679236673616) (lf 106501)) (node (lf 3959791659) (lf 8265105214304626065460) (lf 3959791659) (lf 3959791659)) (node (lf 5436448785) (lf 1022431474152505358) (lf 5436448785) (lf 5436448785)) (node (lf 2007219) (lf 7674701296663068655630) (lf 2007219) (lf 2007219))) (node (node (lf 3154239499) (lf 123153356161031) (lf 3154239499) (lf 3154239499)) (node (lf 11363464596172608782356) (lf 1144039658134208566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 53332287348821) (lf 1022413883576811558) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 999920073488187412) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 8265060173910305767468) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 9371927886321861476428) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 792718200839471130) (lf 3440973) (lf 3440973))) (node (node (lf 794657) (lf 1144016568389681198) (lf 794657) (lf 794657)) (node (lf 14564270277) (lf 1008926171352268890) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 7969876222341210996748) (lf 892971) (lf 892971)) (node (lf 3441021) (lf 7010555471708161441828) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 112159246417996) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 9371972909123995729972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107586627) (lf 972858890016981012) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 6493947549655459119124) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456911) (lf 1135033558861054054) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1026922976333430842) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159866572952) (lf 101161714024504) (lf 123159866572952) (lf 123159866572952)) (node (lf 3391773) (lf 7231844335302459260950) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868947) (lf 9298122878036193493036) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515681) (lf 1026938369496236116) (lf 1515681) (lf 1515681)) (node (lf 15101321377) (lf 675616913946230796) (lf 15101321377) (lf 15101321377)) (node (lf 3277145) (lf 990896381961420826) (lf 3277145) (lf 3277145))) (node (node (lf 88253503491431971867082756) (lf 117655797940270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504331) (lf 9371972933313251541088) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 8191020979543525720078) (lf 1958059) (lf 1958059)) (node (lf 1026915281966759980) (lf 990888686185218086) (lf 1026915281966759980) (lf 1026915281966759980)))) (node (node (node (lf 1646725) (lf 138547525812308) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 112155823800374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1022405086678351898) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 8191075026037589147668) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 1008900880973807660) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 9371927876426256826426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 15235514428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359023) (lf 7674674279463350894614) (lf 3359023) (lf 3359023))) (node (node (lf 4093812749) (lf 9298194935630231552044) (lf 4093812749) (lf 4093812749)) (node (lf 97926681115941660810297348) (lf 1035953265466703956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579)) (node (lf 3375461) (lf 6789194540624220913696) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 1144039658134208558) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 124805308178464) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 6493947546356924235790) (lf 7315497005) (lf 7315497005)) (node (lf 123154362794030) (lf 999895880608219184) (lf 123154362794030) (lf 123154362794030))))) (node (node (node (node (lf 1597573) (lf 98964972961844) (lf 120960775290940) (lf 1597573)) (node (lf 335909) (lf 7896125296833490157620) (lf 335909) (lf 335909)) (node (lf 14966907023) (lf 1022439170599796748) (lf 14966907023) (lf 14966907023)) (node (lf 1657385143260282928) (lf 990883187016384526) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3020038157) (lf 1008926172358901850) (lf 3020038157) (lf 3020038157)) (node (lf 12148170915) (lf 1026940568519524406) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1022435873407041568) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457101795695841518534718) (lf 855765297222090772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117657878806662) (lf 1135001672419295276) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094124077) (lf 112158239785036) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 120960775381080) (lf 8523604059) (lf 8523604059)) (node (lf 3522875) (lf 6789122479731647971354) (lf 3522875) (lf 3522875))) (node (node (lf 6375858203) (lf 123151745204270) (lf 6375858203) (lf 6375858203)) (node (lf 4899528773) (lf 8486529212276024311894) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 8191147079233580695564) (lf 8121016421) (lf 8121016421)) (node (lf 3506547) (lf 7969849211738563002400) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155205) (lf 125351036895237) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 8265123228703135580212) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 1022399588717477908) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 7969930266636251168782) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 1144037459715145824) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 139646433427510) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865737) (lf 1022425978204897318) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 693636810013884438) (lf 3449251) (lf 3449251))) (node (node (lf 10805780629) (lf 963864884029325356) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 9371954907919625748556) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 6493920523659648335884) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 990888685379911706) (lf 3342673) (lf 3342673))) (node (node (lf 123156108083344) (lf 112158239719470) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107537483) (lf 1026940569861783642) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 990906276626694156) (lf 811083) (lf 811083)) (node (lf 3359103) (lf 7674674287159932289060) (lf 3359103) (lf 3359103)))) (node (node (node (lf 598021) (lf 1035940073541779532) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 1135006070466347060) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 7674539170375017906196) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 138546787581957) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 8043744288718243676218) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844702937114) (lf 972878681226281016) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522847) (lf 990879889018322966) (lf 3522847) (lf 3522847))) (node (node (lf 119859250946194) (lf 981879284820557868) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 1144031961552699476) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 8191029985643268849676) (lf 15101305041) (lf 15101305041)) (node (lf 3391835) (lf 8191291202118238208026) (lf 3391835) (lf 3391835))) (node (node (lf 95119098552483) (lf 1035947767908483118) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 1135030259722158176) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 6493929531958414721038) (lf 1663147) (lf 1663147)) (node (lf 1135001673023848492) (lf 855775192826740774) (lf 1135001673023848492) (lf 1135001673023848492)))) (node (node (node (lf 1384601) (lf 1008923970718318597) (lf 1384601) (lf 1384601)) (node (lf 3288719405) (lf 112158239719478) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 124804905009178) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056411) (lf 7231862348601457147924) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 6862999537914772619308) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 1022435875420307518) (lf 139103053766861) (lf 139103053766861)) (node (lf 3391797) (lf 120956345876502) (lf 3391797) (lf 3391797))) (node (node (lf 1279055281267048460) (lf 9372080991117006307372) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 918844288368394372) (lf 126451891093588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 7969714092754625363980) (lf 6778560549) (lf 6778560549)) (node (lf 3359079) (lf 7969786161343779700768) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 138546787581998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 1022399588180606988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 7305604285601620901902) (lf 16980484301) (lf 16980484301)) (node (lf 8926461998) (lf 990906279042613296) (lf 8926461998) (lf 8926461998))))) (node (node (node (node (lf 1597575) (lf 1144013269854748677) (lf 8191237178713918963774) (lf 1597575)) (node (lf 11342766245) (lf 963869282075836468) (lf 11342766245) (lf 11342766245)) (node (lf 999913480043151502) (lf 1022405085873045518) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 811091) (lf 990888684574605326) (lf 811091) (lf 811091))) (node (node (lf 112711552835723) (lf 1144034161046044762) (lf 112711552835723) (lf 112711552835723)) (node (lf 837768498751226002) (lf 1026943867054456886) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 1022408385884373028) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718399) (lf 120956211658772) (lf 17114718399) (lf 17114718399))) (node (node (lf 3825410071) (lf 8043618180232095678508) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 8265105227498765598796) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 124809469722718) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195205) (lf 7305631313796454940698) (lf 3195205) (lf 3195205))) (node (node (lf 6375858191) (lf 139646432886830) (lf 6375858191) (lf 6375858191)) (node (lf 598085) (lf 1035945570093285462) (lf 598085) (lf 598085)) (node (lf 827465) (lf 855760899175579660) (lf 827465) (lf 827465)) (node (lf 3424633) (lf 7969930276531855818784) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 8926462006) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9371927873127721943092) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 1022408384810631188) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 125352379449349) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319140) (lf 8265060181606887161914) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103971162662587912732344344) (lf 96763667513392) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 7674539171474529533974) (lf 3211529) (lf 3211529))) (node (node (lf 14563942553) (lf 1035922479140995116) (lf 14563942553) (lf 14563942553)) (node (lf 17047216314) (lf 1035940072535146572) (lf 17047216314) (lf 17047216314)) (node (lf 1585320401054597152) (lf 7231790286609372577804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 8191183115727181119514) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 123151745450030) (lf 11208532131) (lf 11208532131)) (node (lf 1679563) (lf 9298194960918998990938) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 999920072951316492) (lf 1958125) (lf 1958125)) (node (lf 3473791) (lf 120957285400612) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 102260219002934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369429) (lf 1022424877619511318) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 6125039689778361270292) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 139646903238776) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 963872582892437562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610379350171) (lf 1022439173552586808) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326245) (lf 7305658333195195957270) (lf 3326245) (lf 3326245))) (node (node (lf 2214813709) (lf 1008900882584829996) (lf 2214813709) (lf 2214813709)) (node (lf 14161584323) (lf 119854821228628) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 693631312455745548) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539291) (lf 6789140497428692369440) (lf 3539291) (lf 3539291))) (node (node (lf 99517413531813) (lf 1026943867054456878) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124496039062568972) (lf 9371981942711529554020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1024109) (lf 7231799294908138962958) (lf 1024109) (lf 1024109)) (node (lf 102263507337262) (lf 8191210143922015158310) (lf 102263507337262) (lf 102263507337262)))) (node (node (node (lf 9597722763) (lf 1035945568885194757) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 123151745450038) (lf 11879686313) (lf 11879686313)) (node (lf 103367511405016791359471638) (lf 972862188551864346) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065690684) (lf 7010510426915794632724) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83418980840614172431630340) (lf 8264952087519248678956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178115550791936065562) (lf 9298185936127558189114) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1135030266232520908) (lf 1022431477776384068) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3408183) (lf 990896381692985366) (lf 3408183) (lf 3408183))) (node (node (lf 6375612443) (lf 98961684070446) (lf 6375612443) (lf 6375612443)) (node (lf 1026932878649892996) (lf 139646433427540) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1062975421309026468) (lf 7010501415318493364236) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391851) (lf 7231952427191074488352) (lf 3391851) (lf 3391851))) (node (node (lf 92370185240710) (lf 98961684086836) (lf 92370185240710) (lf 92370185240710)) (node (lf 8707854107422429315212) (lf 1022408384273760268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 8191048001141289992206) (lf 1957999) (lf 1957999)) (node (lf 98964972421172) (lf 936849882932019256) (lf 98964972421172) (lf 98964972421172))))) (node (node (node (node (lf 1335443) (lf 102263507337270) (lf 8191327250706466537534) (lf 1335443)) (node (lf 12416524453) (lf 1035926877187506228) (lf 12416524453) (lf 12416524453)) (node (lf 1071978770662473870) (lf 1022418280012775438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023669) (lf 8191183109130111352846) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 1035951066443415557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286613) (lf 1144037459110920246) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1022421580024102948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089213) (lf 7969930269934786052116) (lf 2089213) (lf 2089213))) (node (node (lf 5972893717) (lf 9297996777246626889772) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 9298122895628379537484) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7010402336126691033100) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260743) (lf 8191075029336124031002) (lf 3260743) (lf 3260743))) (node (node (lf 10551960982613844475918) (lf 1008908577555300398) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 13490512069) (lf 1144031961552978006) (lf 13490512069) (lf 13490512069)) (node (lf 13282196221107966115880) (lf 999876089398919180) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3219847) (lf 8191327234213792120864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 1026922978548154426) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 9298167918430513791028) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933443) (lf 124804502355988) (lf 5704933443) (lf 5704933443)) (node (lf 16443547829) (lf 7674521155976508391444) (lf 16443547829) (lf 16443547829))) (node (node (lf 5436088337) (lf 1144039658738401380) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296204436) (lf 9371864826031473524794) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627905540248) (lf 1022425978875985968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 483355) (lf 8265105209906579554348) (lf 483355) (lf 483355)) (node (lf 1564849) (lf 1144026463994839116) (lf 1564849) (lf 1564849)) (node (lf 123710025179345) (lf 5682272791614206427148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408215) (lf 120956614311962) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 138546787287086) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 9372081016405773746266) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 666610814203101198) (lf 1941675) (lf 1941675)) (node (lf 810742499852582956) (lf 990906278237306916) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 1646727) (lf 126450682986501) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1035930175722176566) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531272257522515988) (lf 1022435872735952918) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8120901689) (lf 7010483405318030360596) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013707411) (lf 1144052852877934716) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8412697184591615311930) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245001371) (lf 124808529051708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 990888685111476246) (lf 3440941) (lf 3440941))) (node (node (lf 4093861901) (lf 1026915281094344748) (lf 4093861901) (lf 4093861901)) (node (lf 46734412128323) (lf 1035951066443415636) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 990876589812301836) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 747685503100567584) (lf 3440993) (lf 3440993))) (node (node (lf 8412490009117514285188) (lf 1144037459110920238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121509793849485) (lf 1135033558257041510) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 990874390923231246) (lf 7315693645) (lf 7315693645)) (node (lf 8926167086) (lf 855780690384879664) (lf 8926167086) (lf 8926167086)))) (node (node (node (lf 10403045515) (lf 117656670634070) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 139646433132598) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484317) (lf 7674638249566820237332) (lf 16980484317) (lf 16980484317))) (node (node (lf 98966248267908) (lf 837764092583657516) (lf 98966248267908) (lf 98966248267908)) (node (lf 1126004372998078634) (lf 9371981919621785370682) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 1022439174357893188) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227961) (lf 7969930271034297679894) (lf 3227961) (lf 3227961))) (node (node (lf 4228128783) (lf 98964099989550) (lf 4228128783) (lf 4228128783)) (node (lf 98531217821732469624815622) (lf 981902374564741206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7010510422517748121612) (lf 6912794663) (lf 6912794663)) (node (lf 3408241) (lf 8191183119025716002848) (lf 3408241) (lf 3408241))) (node (node (lf 126455045701766) (lf 1144013269854765108) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027382927) (lf 1022421578413490188) (lf 14027382927) (lf 14027382927)) (node (lf 7449927727) (lf 720654009731645454) (lf 7449927727) (lf 7449927727)) (node (lf 981883683739484212) (lf 8191327247407931654200) (lf 981883683739484212) (lf 981883683739484212)))))) (node (node (node (node (node (lf 1138821) (lf 1035926877187244037) (lf 972891874627551292) (lf 1138821)) (node (lf 335911) (lf 9297996781644673400884) (lf 335911) (lf 335911)) (node (lf 13624729743) (lf 1022435872064864268) (lf 13624729743) (lf 13624729743)) (node (lf 909393) (lf 7969714093854136991758) (lf 909393) (lf 909393))) (node (node (lf 7453250302387237781643) (lf 1144031962022789206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 1135024762163740726) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902398014) (lf 7010591491709087449108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83573018345606) (lf 1026915279751790636) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064504365) (lf 1008918473160163404) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523620447) (lf 1022435876628267088) (lf 8523620447) (lf 8523620447)) (node (lf 3440955) (lf 999920073622405142) (lf 3440955) (lf 3440955))) (node (node (lf 6375563287) (lf 5637586990) (lf 6375563287) (lf 6375563287)) (node (lf 15503909063) (lf 1008923972329013334) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 7674638245168773726220) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 120957016965152) (lf 3359091) (lf 3359091)))) (node (node (node (lf 172037) (lf 119855693643830) (lf 8191327260602071187536) (lf 172037)) (node (lf 3959808043) (lf 963869284357554228) (lf 3959808043) (lf 3959808043)) (node (lf 6510223433) (lf 1022435872199081998) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 7969849201842958352398) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 123154362990688) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363446580124630417428) (lf 126451891093558) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882133) (lf 1022418281623388198) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 5903651740395191353366) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 8412634126500250615852) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 8412724216084984234060) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 5903624713299868942348) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 7010555466210603302938) (lf 3457357) (lf 3457357))) (node (node (lf 6509830169) (lf 112155823800366) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 9298167939321234718810) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 990899679556829196) (lf 909411) (lf 909411)) (node (lf 3473789) (lf 990888686051000356) (lf 3473789) (lf 3473789)))) (node (node (node (lf 139269) (lf 963882479503720524) (lf 139269) (lf 139269)) (node (lf 97318390292621) (lf 1035926878395613236) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1022435872601735188) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 6789095454835348815892) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 1135033558995271782) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1035930175722389562) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 124806918275128) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 7305631311597431685142) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868939) (lf 9371909854331165917228) (lf 120409073868939) (lf 120409073868939)) (node (lf 1450145) (lf 1035945568885194836) (lf 1450145) (lf 1450145)) (node (lf 123709890961617) (lf 7010438364923710062604) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293529) (lf 8191210137324945391642) (lf 3293529) (lf 3293529))) (node (node (lf 88255274378863047984037892) (lf 1135024762163740718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1035951067651424352) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 5682272792713718054926) (lf 1859787) (lf 1859787)) (node (lf 1035922479140667397) (lf 8191147093527231856678) (lf 1035922479140667397) (lf 1035922479140667397)))) (node (node (node (lf 1253521) (lf 139647037456468) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 963882476215304246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 1022407285701640218) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 94566053429292) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 8412724206189379584058) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 124809468690492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457327) (lf 7969822184643240591382) (lf 3457327) (lf 3457327))) (node (node (lf 1279039888104259596) (lf 9371981911925203976236) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 125907571876035) (lf 125352379449428) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859779) (lf 720652910220017676) (lf 1859779) (lf 1859779)) (node (lf 3424613) (lf 792721499374354464) (lf 3424613) (lf 3424613))) (node (node (lf 30239724216359) (lf 126451891093550) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323533) (lf 138003205611608) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 693632411967373326) (lf 16980484325) (lf 16980484325)) (node (lf 125353251864622) (lf 990896383437815856) (lf 125353251864622) (lf 125353251864622))))) (node (node (node (node (lf 1138823) (lf 98964099989511) (lf 999917870841004092) (lf 1138823)) (node (lf 3825606697) (lf 8486421107193269551156) (lf 3825606697) (lf 3825606697)) (node (lf 16040648847) (lf 1022398488803180558) (lf 16040648847) (lf 16040648847)) (node (lf 974947) (lf 8191102044336818536462) (lf 974947) (lf 974947))) (node (node (lf 5167521805) (lf 1035947767908483077) (lf 5167521805) (lf 5167521805)) (node (lf 12148170899) (lf 1035947767908483126) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 120957017284640) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783967) (lf 882786895388966932) (lf 17114783967) (lf 17114783967))) (node (node (lf 1253401) (lf 1144008871808253996) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 1135019264605585484) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 124809335472216) (lf 8523604055) (lf 8523604055)) (node (lf 3244349) (lf 720660606801412122) (lf 3244349) (lf 3244349))) (node (node (lf 4228046863) (lf 125351036895278) (lf 4228046863) (lf 4228046863)) (node (lf 5436416071) (lf 1026938370838528086) (lf 5436416071) (lf 5436416071)) (node (lf 991335) (lf 828739301277106188) (lf 991335) (lf 991335)) (node (lf 3252619) (lf 990896382364074016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 125353251864630) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 8412697181293080428596) (lf 12550758563) (lf 12550758563)) (node (lf 15101206733) (lf 1022401787740766228) (lf 15101206733) (lf 15101206733)) (node (lf 2056403) (lf 990906276760911886) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 1035953265466703877) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 1144052852273938486) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1022435873809694758) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 981879282807242796) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 8486529206778466173004) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 6789068428839538032652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375445) (lf 8191147086930162090010) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 1144026463994478638) (lf 2617548835) (lf 2617548835)) (node (lf 5167996939) (lf 9298185953719744233562) (lf 5167996939) (lf 5167996939)) (node (lf 811051) (lf 8191291194421656813580) (lf 811051) (lf 811051)) (node (lf 3383707) (lf 855774093315112996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204817) (lf 112158239719429) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 1144013269855305780) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1022408384944848918) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 990876590349172756) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 138547391594616) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8265105217603160948794) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 1022435875017654328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 8191075027137100775446) (lf 3178789) (lf 3178789))) (node (node (lf 119859250946186) (lf 9298140892434703007788) (lf 119859250946186) (lf 119859250946186)) (node (lf 5570617411) (lf 1008926169741606996) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 5903651734897633214476) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440987) (lf 990910675612794906) (lf 3440987) (lf 3440987))) (node (node (lf 99517413499043) (lf 119854821228590) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386436) (lf 1144037459111116896) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 6789077437138304417806) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 1144008872278605868) (lf 120957419618342) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 1646745) (lf 1008923973201428566) (lf 1646745) (lf 1646745)) (node (lf 3288719401) (lf 1144026463994478646) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 1022424877887946778) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 7674584206371291693076) (lf 2056379) (lf 2056379))) (node (node (lf 5704425491) (lf 810742496564248620) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665770) (lf 9371954898024021098554) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218701) (lf 120959030550590) (lf 139103322218701) (lf 139103322218701)) (node (lf 3424565) (lf 999881586957058070) (lf 3424565) (lf 3424565))) (node (node (lf 2214813719) (lf 98959670804526) (lf 2214813719) (lf 2214813719)) (node (lf 8412634141899923931268) (lf 1135033558256894036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 990879888347234316) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457383) (lf 990888685782564896) (lf 3457383) (lf 3457383))) (node (node (lf 88859811084653856798556166) (lf 139646433427502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 1022401787203895308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484269) (lf 7674539167076483022862) (lf 16980484269) (lf 16980484269)) (node (lf 138547391594542) (lf 990910677089189936) (lf 138547391594542) (lf 138547391594542))))) (node (node (node (node (lf 1204363) (lf 1144013270325116980) (lf 990906279982137406) (lf 1204363)) (node (lf 11879653543) (lf 981883680853753908) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074081079438) (lf 1022407284896333838) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811059) (lf 8191147080333092323342) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1144034160575987719) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1035951066443415606) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1022413883442593828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114587327) (lf 999880487445430292) (lf 17114587327) (lf 17114587327))) (node (node (lf 5972893719) (lf 8264979109117012951084) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 8412679180088710447180) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 5534662810227242549260) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 7674566195271317061658) (lf 3293509) (lf 3293509))) (node (node (lf 10551816850932691550222) (lf 102260219002926) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5973352521) (lf 9298194958719975735382) (lf 5973352521) (lf 5973352521)) (node (lf 827433) (lf 936825693676208140) (lf 827433) (lf 827433)) (node (lf 3449251) (lf 990906277968871456) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 8053506055) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 8412724202890844700724) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6789077440436839301140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 125353252028516) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 8412634134196832010298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297584074776) (lf 124806381404208) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 990876590483390486) (lf 3227913) (lf 3227913))) (node (node (lf 14564139161) (lf 94566053740588) (lf 14564139161) (lf 14564139161)) (node (lf 12819308705) (lf 9298194953222417596492) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 7674512144379207122956) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490133) (lf 855768595756974106) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 125351037141038) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 9371981937213971415130) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 5682263785514463297550) (lf 1941731) (lf 1941731)) (node (lf 3506559) (lf 999889283538452516) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1187975) (lf 119855693643860) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 981886979388424246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 1022425977131155478) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 139646433427463) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9298122885732774887482) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 124807320944700) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162407) (lf 8191102048734865047574) (lf 3162407) (lf 3162407))) (node (node (lf 4093911067) (lf 9298167914032467279916) (lf 4093911067) (lf 4093911067)) (node (lf 14161600707) (lf 1135026961187029076) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 7010456379322219577356) (lf 15101272225) (lf 15101272225)) (node (lf 3318163) (lf 738678303845810208) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 1035951066443415598) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531337228) (lf 1135032458745413732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893005) (lf 7305586271203111387150) (lf 893005) (lf 893005)) (node (lf 112159112134702) (lf 990910676418101286) (lf 112159112134702) (lf 112159112134702)))) (node (node (node (lf 10403029131) (lf 1035945570965700694) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 125351037141046) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215052822) (lf 1022435873004388378) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 208915598884924) (lf 6789194534027151147028) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 810731505810817156) (lf 810742498980167724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 9371972912422530613306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 972885278296047684) (lf 138553297944780) (lf 138553297944780)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567))) (node (node (lf 2214780943) (lf 963869282075574318) (lf 2214780943) (lf 2214780943)) (node (lf 1630279) (lf 1144052852273938516) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 7674584201973245181964) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457387) (lf 7674674284960909033504) (lf 3457387) (lf 3457387))) (node (node (lf 1035920284480454790) (lf 1008905279020384308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 1022413881831981068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040495) (lf 6125039686479826386958) (lf 1040495) (lf 1040495)) (node (lf 837768495663366196) (lf 120958627577912) (lf 837768495663366196) (lf 837768495663366196))))) (node (node (node (node (lf 1597587) (lf 112155286749189) (lf 999920076306759742) (lf 1597587)) (node (lf 12416589993) (lf 98964100251700) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 124804099702798) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 855761998687207438) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 1035951068658057312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 1035953265466703926) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1022424878559035428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089185) (lf 990906277163565076) (lf 2089185) (lf 2089185))) (node (node (lf 3825475609) (lf 9371783753541599313964) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 9371909871923351961676) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 7674485122781442850828) (lf 17114587355) (lf 17114587355)) (node (lf 3293511) (lf 738675005310926874) (lf 3293511) (lf 3293511))) (node (node (lf 10551960982613441822734) (lf 1026922976333217838) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7674701295563557027852) (lf 909421) (lf 909421)) (node (lf 3375485) (lf 999920074293493792) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1171591) (lf 102263507845178) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 9371954894725486215220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 1022424877485293588) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 7969669061156398088212) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 126451891093509) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 963872580610719802) (lf 34638441930803) (lf 34638441930803)) (node (lf 123159866687640) (lf 1022431476434206768) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244303) (lf 6789122477532624715798) (lf 3244303) (lf 3244303))) (node (node (lf 745499) (lf 8412679162496524402732) (lf 745499) (lf 745499)) (node (lf 1564833) (lf 9372081008709192351820) (lf 1564833) (lf 1564833)) (node (lf 15101321433) (lf 5903633720499123699724) (lf 15101321433) (lf 15101321433)) (node (lf 3424599) (lf 999883785980313626) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 139646433132590) (lf 1351717) (lf 1351717)) (node (lf 1794251) (lf 8486529217773582450784) (lf 1794251) (lf 1794251)) (node (lf 1958115) (lf 7010429358823966933006) (lf 1958115) (lf 1958115)) (node (lf 94566925910060) (lf 8191291207615796346916) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1187973) (lf 126450682986503) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 102262634922038) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544182333624451366932) (lf 124809334931478) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264353848) (lf 7674566191972782178324) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161191059) (lf 810742494416715820) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 8486484160886587736122) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 118753900298300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457325) (lf 8191147084731138834454) (lf 3457325) (lf 3457325))) (node (node (lf 2214764557) (lf 9298185928430976794668) (lf 2214764557) (lf 2214764557)) (node (lf 55531042086981) (lf 123153356161108) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 8191048000041778364428) (lf 827491) (lf 827491)) (node (lf 3473761) (lf 7010510433512864399392) (lf 3473761) (lf 3473761))) (node (node (lf 8412526037914533249156) (lf 1035953265466703918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301381) (lf 1144040757646000230) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 8191029986742780477454) (lf 7315693613) (lf 7315693613)) (node (lf 117656670355502) (lf 882802288551755824) (lf 117656670355502) (lf 117656670355502)))) (node (node (node (lf 11476787339) (lf 117656804851798) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 981902372551442486) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 1022413883174158368) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703836) (lf 7969786154746709934100) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 94563637575724) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 1135009369001230394) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 1022435875957178438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 990906277297782806) (lf 3277113) (lf 3277113))) (node (node (lf 6375612431) (lf 1135006070465789998) (lf 6375612431) (lf 6375612431)) (node (lf 14430052551) (lf 9298140915524447191126) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 7969741114352389636108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457393) (lf 855771894291857440) (lf 3457393) (lf 3457393))) (node (node (lf 1384489) (lf 8043618184630142189620) (lf 1384489) (lf 1384489)) (node (lf 16040845521) (lf 1022424876948422668) (lf 16040845521) (lf 16040845521)) (node (lf 8523735087) (lf 7010483402019495477262) (lf 8523735087) (lf 8523735087)) (node (lf 1008905281503756340) (lf 936853181466918972) (lf 1008905281503756340) (lf 1008905281503756340)))))))
set_option maxRecDepth 524288 in
private def p32528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6447b90e30bea18143448a4ea233193434347618cc21eb43d886b10d561e7c3a69118837b29340f990c703791abe3578760a18f25f419589fa837b28ec0d28145028e04ec219866f10222034407880b203e3e4426b8347068a400c7f48ff9063223dc11582fd0c560a4401189fb22361d6435886c9033204041658a271faa431c1c281bca237083c2998531017e0e5c09190af80aa42bc17441f3863a435c09d8a4d0cc228ec2198333149e0cf419f897d0bfe1a243d687b70d621abc3ac86cb034a07ca88cc4cd222b168c33941f39ee214cc0cd825f083e02847b181f30831435e86b91150666293a88ad0d7063a29341d4813b0cc210cc4be85ff0d121ec4355874d099a445286bca4d0866446452790d70cc2446c3a5874d0d621aac3cf87b10d12167c339511b875204ec80f84cd09b228c288cc5cd0b8619bc34c862b05f9445e070810ca22727ec820c5f721153b4e34086a2897f129423944bb8d3a293224fc4bb00de12fa219ced3149e10cc2838a3a88673b4c527849f046208bc2e685c509f619bc408880d0a1a143c8208a31144e05140118381083a104c21980a89da7127c2e2866f1da628c419984fb0d32195c8898a269da7127c4be8231045e17342e284fb0cde2044406902d05f6051434c86570caa27ec0868a27148e07f4080832b03d63b4a88ac3bf1461444e27e84b8893f444c513849f149e141425c5113893e293c302849f149e195c27d91118cde0ccc34c51098142106225cc69f1475127e337910909720bf224cc49f0c521262882c5ff0cc619341968684897318d42878a2705260a4431584fb10222034882850d0a0e28c451d814700460e0424084a10972041a884d109220944363cb87b287830f041de8022a213143c513831d09f619bc408850d0a0e28c451d83bf028e112426f84eb09d2293450885e12212443452391078cc6441a887d0d9221544361c3841d0826031c054510b8cc619242fd8684a213198c3018a47220f192485e90e08aff15842bf51058cde410627d850d0a1e28c48208a26a207159430183870cb21622880c3b521c543fe10a857283ef15942b481f68ee71ac43b985b28ea71abc3a950fd8f461d3287dc3c521ed43e6042814521ef0f0c01143b787760edc01150f58d0641e683c874ca1e7007c0a550f18bde094a877c6110d0543b62b38569004543ae2f6867514991c9e3c08726a19f433c34150e9a1ae17dc33190cf0d09439e3d087a30ef9439681b877aa1c717c485050e18bee437e3318684a1bb158c31c85e70ae506f60de81fca1b7158c2f590a083e7181452781f321af25f4868c32d13f542e619189fa83e716d486881f3149a171485c85e321ad436685987aca17316d4868821503e629343028a4f219e198410b85f50b8a1a143d686b10f3e19d4129831911ed07ce0f988110c0607f20f9d0d103e6291c10a90b8a1af429447b50d5844609b413250b98b1642e452145c18b8a170417e47758eea16ca869c41f0c194346408860303f5433e32689faa1631a348588264a19b16cc3a887810eed432e14282eea193089c14282f6a18f204424b84a1218b04ac08350c38baa43063308672a17f144c51d50b98b7e16d485c46838cc61a0a85ec7ad21771ac43cf8672a17318e42b950b78e961ebc39050b58e9642ce3d7879e8dcf1e0437350b18dce1e043da41f5808607d2173c2e700aa42be37f86b98ef21ae215ec031042a06d40ef42b38566189415e40df8892138206ec0df01ba18da856c28b05f912063158635092d11ee23d84810c6d42ae1cd83991f2942a60da81dca14f42842e7866d02a1429610b821504a5428e108820d1eca092c7aa50a18cde08ac2e7509f8c060ed42e7509d81b603da84dc20f05c9123e06d812f01ed122624784890c6d4266074802d01f1425e2b2866b0caa18da84ac0db055e03da849c099013617c4129509186720d0c7b44099805a0262368c79d0da1423e10a8043036a07e238cc79b0e3119e6358879f0cf14236115825904a60c0c03b80cb01351d9e0e183130ecd422e331864d065e1a32844d0890cf21e7c35887030f0e0bbc2d7861aa11316842d290878c360bbc842c78b0f2e1c1a841c0d901f5415e336851320ad1d9e1af80910abe15bc3b386ad0dba1c9483985b107a942063d78702a0ff198c142864d05ee4144342507da0be14ba83dc7af0eb141e635587b0a0ef18d4273502da05a139a83ac66f04560c02382c6630e0a1c2c35586af0f621d4c34185a9099941ce2f2904aa0e317bc12b506f85160aea836c4a50a5d15c62b18570a0d70bfc18086250b7a19fa834c66d2081419e33485ed077219fc31184e4a0cb198c194813d061a089417950638626070c0798e68a0c3050c17b505fa06e1d6282ec1010331416e1b48022a0b319b4224851b20af0efc26f50558cda112428d83bf09cd414e2f183150ce941362838663027a4134358879f0ced41463d8904f8f461c12826c6630e061eb417886130d0d412e0488244a09309fc17750478cc61d2c3a686b10d561e7c3d886730b3e1a0a822c143044e132c30c82f6a08706942985041877e1124273503f8cc617fc1118685207b16cc3d887758f461dd281dc6650876132281cc66502860bca81bc7af0f5940d609f84cca067139431a8302a06302440b5502f89ca40b622784510045) (ReplayFast.packedGroup 6 0xb2c76c514b8cca199c57145df8bbe070c11f51498cca198c5de51478bfa1924346514582a6057c6ae5143876a10628a0cea502be36d2762c05b0026077a700ce011d8a060c78951299e363b340c18e08a1a3003c008814a8cf3198433c47a1a1a21e82859c66121651c0e89487028ceb198433a46df8f021b7a89fc15918c919de3308676a093089c82450bf8882142426550b38cea42cc85f513d8a121a0a89dcd551ace05647874d5582a6057c6aa46798cf21c0a89cc47d0c6d44de3338227063e0bba85bc6e70e114216842861a8dcb1ebc372478fa16e0f3a3b4c7810ed11ade3c786b700a91b0e3cd86c28f131e8c3c4861aa26b0b4c3d986f78f2e1bda3c5c7970f16186a376c7a30dd944ce187830b0f7944c60688072a22b1cbc22e50eb80aa071c36886b48deb413c37a50e9917622f403950cf818e01ca0a7c13700e505360a780170299432e88a903a8eef0bcc3bb84d0a17319b430283bf0d3218a426f507b834a14ca835c29305220eda3d6c665050a050c83084cb0eef1c3438987548edf199c19191188e9714cc39fd07b0e951aae32986aa8e431e5c39f46898e261c32339c7810edd16e63338323219516ce333828506420bba0dec1bd149e1a2450286630ba241ac3d687af0f3e1c8483587ad0f5e1e7c85c8a430abe1ed43c08777037a293c2fb85b914621a2450286630ba20eb42d9822511ee17bc33950b9837a293c3448a050bce19ce3398a4ca0d706f48748a4ea06b42e45024721942217c42f690eb11ee0c3c52645b9837a293c81a85ef11ee17dc2f38a430bda284433e85d10b7616e450f835f20d61a8451d84230e421ebc3d690cf09f6140c26f90bb8892289a390c55f0eca1c842b7823d07ad41ae5218a11143e0d7c2dd85b9101a40141b98375089e0e8c26f906b201140d60de8a4f0d1228142db85b5149a19cc85d88f70bd6290c2fb9035144e162c5238659070e160285dc1bd149e1a2450286730f3e1ebc85d50bf8f5a1c0c342c6630d0a184c17750bb8e0606f4527868920ca281281ac79f0f5e1eb40de8a4f0973192c2878682837b12ec25c8a310a3e06f450284b914620c4481a89faa0731d6c29850358cce0a141909035086e11245138653211140d633385bb0b72139c09d867305e21ac6840879e897312e40de8a050d3a2934339879f0f5e1d2c38187a50f2e1e2c333903511ee0c3c11286b1142217a4521855f207242ec27d8521144e050c22084caa177199c2dc85b50d3218fc32b89fb144e0a14220861aa0730c7481c46b1837a281434e8a4d0ce61e7c3d7874b0d6140d60de8a050d3a2934339879f0f5e1d2c2f88a110d630eb421946738cce19ca34dc44109fa1322219c6670286140426641bda17e28c409f85bd217e28c40de8521144e11042dd869b149a198421985d12176132a34dc689149e1ac434d8a3a8d6342fc5188689149e06f4358866f0d2e1a4c2e7863305f91ac633284330ba217b42f78a1111ee0eb4211809107a61c84358874b206944be87685cea1a31e8c3ad50bf837a1a2428f8a4e8ec31ac43d691128d5b19242fd86828d57040416b468b8ec21a2a344c97d0d121aac3d086aca0d7108c85f480b9d3205847c746ad886643442ff8663101628c48358a270c961a343d986ad0e7e44bc8988a4d143e27ec08086a108e6129451d51318cc644c2897c80b146241ac5138439143d19ce2e88672a0d7146c0de480b901604ec331843320d61a2686885ff0cc610cc3d88688a25b0ed41f6480b886643442ff86630d121ec4355874d225e28c4405912ca25f43442ff8663086644bc52686890f5a1ac43cf91318baa19ca897c80d102240cc2758a3b143e069486885ff0cc606f421986890f5a1ac43ac8531094a146c51350338cde40bc181903305220a4c87d46b98d720152817c66f0b9a08bc118902e8dfb1e3c37e47018eae1c02896c13f099544ae2208472a2531ac436d51278bee1a0a892c7770b6543de337863505220a4c87b84e6a17b113c01141bd837a10cc34f86a1149e293433185f70baa42f4867511b8d561e82886c69f149d43be332876121761a2a863d10d0e7d42ee85d874aa0ef1ebc3a5468b8cca133426585a921dd06f63458a31027e19940de8433218e1a7452785f70d121ec4835c6ab0e9a132c405c43b143d1a2e51d81a5037a10cc406906b09da2844391868b11ee02740488d71218e0cfc6d147238cde051c1e2907722391a2e115906b037a19ec2768a11143e1c8c51d81a50cde2044406868b0c6618d41488293004627ec1e185cf09ce17d417c880b101f1a74527480b94760694219880f1016433c19787ad1f221ac41a383450eb23fa488d8ff88d1708ac219866f1022203418182fd028a135c26c831d21da429c31b85f50d2a18fc527868b22471eb435887592243108c299511f8cc61a2288ec66f0462051c18150d780d601bc0d64723947606940de84330ba217bc2f388f7148602441af842307ae1c8c355875b0a6541ae51d81a508663e7c8638cf1867e407a0f9c66f20d506f686381bd147629343308433101e202c199833d067e0ce452789fb22321eb43588759034a3dc488d8f7c837b06f4526907511ee178c21986610cde0c0417f85c50c561a644fd8a4f217a44620dec433149a04ec0de8a310ec207cc863901f19e2435c33084f52006)) (q (ReplayFast.packedGroup 6 0x1a1a90fc25907d215e290ec7310f61486e0d28f7ca433453c18152178cb218da8cec42f076a180c8ce52158bd2484e31e8570a42316b4264520f8882481a906c6050d31482e03a8022a413178c8605207827e132a902c1012407129c2395201894e116a8ffc5c5215947f60928106a3f70a2c18151f98eaa1d4c34487b70f4616ac84551f783b215ca8fac5610ca21e2a8f9c28b05fd47c611883008ee7088c3b951ef86220bc28f6c3170ced47ae0808ef2a3d31d2432f51e7820212a477951e5821a445c07182fea3c71aec3cf51e180e2477e03684c4a2db191c8b651dd8c3611ca8edc1010ca612fe21c84bea3b3040489551d78b9a095a3d6c2270f59475610c81faa3a701a403681aca3a307ac7e651cf826606b403482eaa25f051c0a282fb225d4736035836ea3970cf417e51c980ce10d28e3c13d05e1471614582b6a3870efc26f51c1867a1a628dfcf0502ee38c28dec127020d46ee0ec85eb0af146e603384c4a36f0ccc8d351b58b4643028d9c27f05e946c621c845aa35f192c252868720be14c23d7c3290f5d46b611582fca3570a2c31b42998e661d243c5845d0532197a8d4c5db2181455e23991570995469e11590aca34b01e404c51a3839e094a8d0c43b208d428e1dc90a2a33f1b1c0b5519d870e104a8ccd1990a6146561aa836ca08f413482384c90f624652345c13f0d15466e2548530a18f431c23951998eb61d6488d90372182167c3415197a06e13248cac5a90d05464e1bb8580a3231d4c265518f8f62463688d90c0a31716042c385b5230f43fc8c381f4a313436433a5187836a15ca8c2c1e506ee16228c1c6750d620bc28c0c5dd094a10e41af845b079e1c9c39a517f827a432a30dc7410c3545f630086550b0145ee36b8362a2f343f42645177862e19d28bac081082d0dae2f4836b0ae1457e2f3915ea2e701f4054517181c245be0948106a073413481c516d895641343c9865ea2d71c843a7516986121e328b3c1d9056945963d890fd2075458e2f18674a2ab069409f9154a09b43f488d904ca2c3040c36186a8a2bf18e42b8515d81c205228adc42f076a104a818c1a520614556265873f8e7e14c28a3c45b0e6e1daa892c5e12181432e11390caa233178485890b5218143561df84eb09bd432e188867521931ac417950bf81a206b2858c441075a1322851c4e909bd1136262844ca12b09dc13a8072a1270384083444d8932125c2268106a1231c8423844158b861052846c35107111a9635286a8a0770eb481d47778cce1dda844c663216141fe337908ca08b0c9482250618cc24222040c03f01011eb619087aca09b1984865502d8cda40b2824c02d2125355610990a28f5f0c4482647a38cce41823cec32320fd1e6e33191548f2f198c8a3479582c235523c6c66720911e1e33190be8d37199434d47818bf243523bfc31f21911de633191188edb0d148484763825e4252179c66705e5071e01481c6839300a40e441c5805207121b1c02b06c50d86015836086cb00ac1b241038072040a07ac02701e9029e01b80a683df00ec0f741f1807607c20f6c03b03d9072e01481ca86f700f41bd437d807a0df21bcc03d06f11a1e33186868d8b1e8c36247318f461cc235dc7af0d751cee3d7876c8e3b1ebc39d46f38f5e1bca364c7af0d911c4e3bc871c8de31c4c37846e38e261b8a366c7130d991d063b187408e6f1d8c39b46cb8ec61b2a363c7630d8d1dc63c091248eaf1e043bf47498f2e1e52377c7970ddd1cce3cb87328e231c443a4472d8e221cb238ac7570ee11b663ab86d88da71d5c36946a78f3a1a9a36bc79d0e291a963cd86a48d7b1e6c36b461b8f1a186a35dc7870c35015635e80548d6b1aec02a46b38d6a0152354c6b300a9001635480048d4f1a9c002515986be17741ea808904b206fc2b7470d8e1a1c4c3dc868c8e9b1434194814305e2186433182f30b62184c2d5868d0f621e8c3a684d085df199c17742f78cce0bda178c66705e10bd633382f48d1b198c34644cd8cca1332268c66509a1132633284c88997199426544cf8cca133a2b7c55f0add1d9e2f28766a18b010486250b98a3e42e210ac21503e943fe2b190fea1e308ac87851178082445a06fc66d01bd42b633790aca1530854854448f805e123a84ec02f213907e602181f883fb010c0fe4389808a0e2234cc66b0d3107ee02181fa83bb00c40ee44e38cda138a270c66d09c10c16337830489cf19b427344df8cda137a272c66d09c9419e2769066813b00b404e409b805a026a1acc56706b103ee01780fa81f300bc07c40f7805e03da2c4c5650b11420e017908282130104084410d80820432085c041021502a601f80a8813f00b404f41078082041a07ec02f01f915ce2b185728aef158c2bb45878aca161a2c2c5650b09160e2b285828b0315942c041db8062076a0f1c03103c5077e01881de83c300c40f0436f80660dba1b6c03306d90dce019837286e300cc1b8437580660dd217ec66f05f90bfe33782fe860319bc18043038cde0c0a829c66120a515d62b185748af3158c2bc467f8cd219fa8a5c6612295452633091489d8b00c476241f7808607da8abc16f0a614556198850f228d1a963528004810302a403f80810b9d454e26a814ca2a30e242b383570c6d453e2e48231045e18dc8a6c44b089a008a7e1cfc31fb6) (ReplayFast.packedGroup 6 0x1d420e84f10a36042419c938f272e307c0b08c0ea72f05c40bb817d1d5d4e56013802b187d4e4e2e4834304ad4e061a19380a7234e1c5fd815f18794e1e0b09386a7034d741579380a713003c02b809aa6ab16fc2e3841281a717bc310867f0b92034c9c4834304a60956157935c81a701142e485650ace15341cf8389256e096412b8031043a034c12a935500e532a6654816118694e3e6328c83271b056c618538ba14a07e29c4c34327014e1e0b18beaa70b4dd49be852d02c23382855d0ab07324df29c0d381270732243058c7ea7034e049be4ca58422081c6525381a6fe182c0b08cb6a6ff182c61b537d99ba0584621537b8b7e171c95f8418a6f301d40545377a6ee3234649852719114dde9bb8d070a52342a9bbc52d0a56344a9bacc470a5a310a9b9c13707421312616cc4108d630b29b8c12d01f94dbe363870aa6db158c2b2936b96ce162c5b65369961a2c2c2c68b08a6cf036c07d5365948e162c5215363815a1ae29b0d09d00b24cc29afc56d14854d762b1856926692efe2c78593177d4d6e00b809aa6b315b46425357807a00e462b535582524d4a5a3c5630aca2d1c2c68b44a6a7189c318849d07f6126a9a8cc911a1214b4687534f8b62133a9a6cc8508b232329a5c4fd0882132a9a4c5630ace0dc29a3c7150d694d161ef83a306dd4d0e22091f4a6830b2c6265331805e4cc299fc12f01f94cf61d180cd07c210d299dc7b1209e0bc299ccc0b02be312a95bc0cd256d095609b8073043e087412a5337807e011420e5335843a077a999cc8118f60a7c6184d039a06344c2358c60a663036c03b90eca65f18e433f532d8bee190486f51f78c7a47da995c50909fe2b3a994cacd0a062b6a84dc6b50e02426a993c5eb0ae14c961a88370892b0efc20c448d891a125431b5323843207e2990c0d9024a042298fc0cb01314a1e22092869e3f0a4411782fc9cd33c7c6b981591cd14c762f483690af14c6e2f88258a633051c8f85317826242727dbcd9d1f6e08e47f2531589561904965d2cb0a614c4e0619172a17b173411790bd09bd4c461dc84e909c543de31a90f6a61f17341178231205947a68f487b2a61b193486f530b8cb2453a984c4ab20714c1e3c8865ea26b09f489a502f824e0422182c63509a6136c8178304838f08340e353058a3a1a62981c655066607ba980c12902154bfe0338106a223181488850f789ce0f1487b52fd839e4b5a24bc3870cb2125a89ec64b22794bee26d9032a5f317ac12b52f780ee0c0284fc565213d4bd634487b921bd4bce0808eeaa5e3144485152ef8dda1e4a976d0df0b560bba22ac6ef0e921e2c15284550cbd49e693c90dea5d746541b68351092d4ba63b48750a5cf09f435d52e586b60f3a971c22505dd4b860ec92df84a6096413b809aa5bb10bc896505d865e417296dc511092d4b660ec81d320b64b6296bc28b25ad4b661dc911d07ea0fb40668098a5af41bc15a812f01f14b5681b90dea5a7141c968c7b70d5e41ea3c2c6e30f094b3e12d8257039e08b401152cd861619d2965d05f0d054b261bb8358a1cb439434151f78bd647da963c997258b0c8c4c3514f8cde453a93ec435018e1072082c01d002e041493e52c381ba3bea960d09f0711039607280e30c6d4afe03a80c101514af62da85c307e10fde1fb85bb07dd0f761f583dd0b9d4aee148822f06053bee09680f88e2f1b4c38b472b8e5610aa35ec5bd0b9a0fca20dc0ed053e116415c8a1a882b105420d4591807a00e477d41ef8c021a620e3c03b005206bc2c881ef0d7a1b3c3548595038d4ae60698434a56f0f9421a52b58c0a450a959c5b50b860fca496d2b3095612a449652b3926e12944a150eb826a130a2c8c0290b22162c87552b181c24312957c5bb0b9a094a956c5ef255718ec33f43e787b20f9c2e752a98aa610d2953c0e70c6d4a960dc81dea547154c26252a181b603e294fce5d02ca3dfa94ec07701354a6e041814aa5330b2c0d781f08d0b199c94b87710e121ed434252978c1e185c94ad0df20a20bba949c0792523033404d528f8436077a946c3c124c14a2e10e81dca513112424d52878c8a12a427e8470a01f403c803852b1f094a16332866317754a0e14290609ed702c40578f6aa50302f40598df8a4ff1b4c35a4fef9ede3fb67f7852d1fd949f68a6849aa4f7089c133508d873a423293cc7490f6549de12581dca4eb19ec31c837107d949ce019802d07e149c688f905f0a651a960f486a4a4df04c407e526d8c4a0c0a935c293060549a625280f324cf10e422e52658192027a931c1270215498630185cea4bf01dc0a5525d80fa052a92dc1831bfd496607982a4a4af1abc2985243894a490c25f525588724812929c4a50a6149462ee9224a49f0eb41ea524d81e61182925c6410d0d492607484530036052a923c75d0a6149160708108a48714c438e8758a48309f4169523f837e0d6c2bc523d8c824882918c7550ea61a243db9230a477019c07c50898bfe422291cc603246f19641c38580a46b09f43c5523386621a1a918c329223e1a1c2d5861305ed48b6198922ca08f10ec3209046a45f0c2c3c6522d8bfe447a915c6430f1548a609f92278876132a912c35f0add488e0ec82baa29f0a2c8a790aca3f30a1419091f88dfb41e426646e98dd21bf417451678c7a459a910d0c121b2))) (q (q (ReplayFast.packedGroup 6 0x77a9a6c3e901354cce064809aa553054c7b3527f86a20e741b651df8cae148490650ab871e0de2852c0750182026a84dc0772091080606d82009aab002400880729a4b001c007807299b7037407c42ab8556077a657c6030b0501ee03c807b0b9d32a61d3812b090612f2638c34b0afa0dea207c0c101310fe61fc84030b9d101e1d392a886c30e341a5837906c21b5c38d435586aa0dca1a6c407081e173a102c20506991c0629d81ac85cb1ad438082e4840304c407c41af840206bc0e44713843a15ca001c7130d72000c1bc47958f2a34940ab8d3098db18ec31c81de89df13bc0b1815717dd31a661e81572739314e03e90ec987b31dc2968c72948717245214be5987a326466382a118712d960578c2494870964947825686c7163c5b2434d858a0b92105c58b166903be2b185651482163c52140d381de0d8c1058c7101a617bc310867f17ca055c9cf834c97cb31a4305939f18e50d365f28cb681a731c4319820b0bde188433f80ef01a6092c15a9397069a420c636816f18a531c610580ef01a617bc310867f0b92095c1a684ef98da05545fd420b8b9217bc10584ef04b2086c12b44ef8bde172410590a503fe01b4034805b0ace158c310867f06c60dc407781a1253a4cc41e384ef07ca4e542628c7104364df465490ab270a02f401d937f02321cae35b872a98e301b402d85c918ce4254129420b8bde188433f80d30416015c638929d09da4342638c059002217bc31085c90c66158c2b48259274a077a105c5630bde188406985c90c6615a438b820b00ce032c12c81df25420ada105c5ef01a61c5c310867f06c603bc2e48c6700e631c494e84ef049618cc31082b52662082c6638c3d195d082e94e83e5266205841058399188532be0d2939898e3043c2f780d30ace158c310836306e203bc2e48c670c6615a412c81df052e0adc06d8125026243b403e8c6b100a307c0bb8c52900b058c5ff8c0717d20e6c109880498d7331c0b18bf898cf00c4016825886c703bc06985ef0c4219fc02e806500d601bc038838b06c61c5c1198c67198e084c08f8c6b049601dc94e9331193643b41f483e5272a30f40708cd919ba314c2b680bd007249fa635d2a12721319e38b816104164a849c348058056197401b80af215d082e31985630c4208cc125929d26620ad461983e907ca4e5461c8c43187e082c14d856d023e02f4402927e8e2f172431985630ad2188412b82532662426a1b1c06f00d603bc2f786210cfe17249cb836304ae1c5c0ab8c6918ce1b3c04d4c6787ca182c639471780d632dc38b809b07ca2f963058cdc8e2f01bc367c01701f1115e35c865d0dfe0ba21b1c0ef272e01bc06985ef0c4219fc319834d18da05545fd824b056a03f21a6c34d272e18cc2b185670c42058c0ab8bef04964d7415a8c6718de49bc14d856d18ee1974521434d998e055c63541cb99b6055c63840ef81a617bc3108caf0cfe15248ef85c90c661c5c9c682b7251e09640658347190230c408d933318f6159c2b18cb3190a2f942b282331aaa4e3c9a68395027615b41e384ed0396290450d8a2f06c6127c26286cf01de115c1a6846502561b0c2678c4d02061d3c16191f4a51f158c2b4928ea3bf158c2f786210cfe32bc2a48717271a18cc06982b70b9215a412991df03bd4e3609884c48e2f158c2f78621195e034c2e486330ad201ac03780710e2e4e3412b82530136077c00b93a581f20ada9c6c07100de01ac2b18569068e320c9a6927727022fc407c80db26db0574632534d99061724319862104b20ad494e926f19974e346324717995e0e9c1d0838b00e2159c2b185ef0c4232cc06985c70b9218cc2b483c707e2332c15b81df04a60d1c6428c87266631ec1a58363846635542b681cb0e2e0d8a665c5670ac617bc310867f195e32cc2e383a707e21524038806f00d6034c319856924de0ad493b8ccb035a0d22676c0bf01623092665c33f270532ce1d28370995f159c2b185ef0c4219fc657837100e2034c65985650ad207e466583471901332e2f786210cfe034c6578cb30b9218cc2b1856919960964676821b21370adc0ef4ced81b20d1c9d2865d1919332e2f786210cfe32bc2b1856726b932ce2e485630ace4d7412b4caf8d424d341a3833f0c6617242f7825304ae158c06986210cfe15a49d382b703be0af403881ff273e32bc6658cb319da4dfc6214ced853a336432e845926d9332e6678ce1053a311a657d3951996333c6838c47195e33046768399017e046c01d82c52135332e9b28cb39966182c66553a78bde172412b93a181924d7e09681aca69b1594069856919023234642865d26be4db49a68c31274203640fc93a481b3049406c80f8a74b31f42b28563190231341658aa12747162c55353658ac6159432e9364948f162c52349f5859627d261ed3a3187a0a6c61953a3853a0a7c64d535f9906320431985630c4231ec15a829b26bd4e8603681d501f94e7e2a692b6a73b33742968ce0a7370f9404d4c95841a081c64a527fa4fe072a9ccc5630aca28ec51b858d14714e5e9cb816102ae30ba9cbcc3d02a631b2069c34501a54e4e05a80bd18054e066418bf102ca30c2069c5ef0b92034c1a18252a6bb0fa41b94b47968e2d22069c0d30bde188433f85bf0b8e4d7415793810a9a4e4c1f280cd256e4a7404d806f002e) (ReplayFast.packedGroup 6 0x10e4830547fa8fe14e42a28f86a8ff3e242a89010a8fb05646b7547b86b615c2a3cc1831c6541863299060a8ef420483b843b02825172a3ac15308b951ce22490590a92125a941c64725051156323827d08a951c60508494a8df25345d9946d83d61e02578c17502e213242d8826694072bc490a8a02a8d7009c0158460a8d317a42ba464f8ac2193aa33c06726b5037606e80faa8cb0efc28984e2a8c74a9c0a4460786be157c1d685d70e4e1dc430383cea8c3112431b545f86d215c2a2ec4cf0b620bca900c4392401516e1dc83f507da150406693b326211e163c2860ca8b3154c2ac8f9a8dc305ac36386e0a8af41dc26754558e0e133c2d6878a8c9f193c3c550cd8dce09940f285828da71b4c002460f887617e411386670bae50ac866860f0c2e1d52a29c6010caa160aa28c4a708b91d56333874f0eaa1e2c34485af05ed43361d690cc8a331464906530f876a4c3aa27c031005a0942a26c3c90c19512e00d801f0291480e3229202a89310bc1da83f282a3007c0a852238c7a488a91ac6472469511e363816ca88b3dbc70a81771db9510e04885e504854336866942aa8833a546cd815f1f0d50fe2538b9ea87b3b2c0c88e06a87737f476081911f1150e60b28f86a7cf382476681911f3d4f469f393d11ddd4f9e0bd81771c45373e6e78f7d1d7e06446fd4dcfa7ce3ba40bf8dcea86f04bc950543582b63c328fdc22b23f550ce0bf8dcca61f10bc20c50f7a61e43dc181539da73a3f9282dc63d20b550c62c98bdc9d033a0479681591b1550be2b086baa85b1d5c30652e986be4ba4a15c43b285545663b4872722b150ae1d684cea85301ec04d542785a61bcc3c85425a5e2052aa11d2df00ee0962974d2e90add5086065809ea83f16d42e183ec86a70d4c1b9541d9c423e1c0bb8eeca0b717a42b8905b0ae53c967928f66a5cb4b942b850f3803643caa0dcf0b02ba358a792cd8302aa3c92a0cc645094e197aa0bc1bf0ae54d1e1cc9346870b01141c28022a82b03349d951758b8a17242e69174a827163c5ea5411810a01dc1f9540f8876133aa06d27f0ae1431624090c50941502e1b68570a81301c4a03c1db0ae55016332843b0f11416e0e9905aa2f344f4220850922f21ec29d2c07701394a2e14593a501b641bc94582b6a74b0a2c96b81dd00da08749d246f9844e0a140f582d104ca1b9c37c51a38452468aa01c32114f95006980810b024a0ada9ffc6410c9a29ea9fec3b909c543ee31a828f21f6139a9fdc0230706104a9fcc3c500454fde22783c309bd4fd61dc90e286af0d5c8be45b38cea1ac42d9468b8a1a1a2a9f9c22b04a54fc69f792ba8eef14340a1911f0d0e16ac2d486110eed4bc622492f0a7df006400e814aa7db006411492dea5ef027403c92f6a7d7285c1d68a0aa59b0c54111826d20a61b8e2ef86e30f5546268c490dea45f4b34358922ea7d309fc18491c6a5c709fc18392e286c7164c1b1528d8aca4a3290cc66f243144be337912ea07b198c81e53e58baa4f929f1c5d527c5487e2f4921ea7c318948d650bd846242f238bc5b70e2d000e01e8002a4eb17b493a51af8a0646ba902c653240945460229150a08b199c82245b98c9a16e29d8c63d27c14cae03392a08d9b143c3665329a6564ca2082c06102094bee26992faa52f169c94b52558ca64952992c28527d14c362fb930ca26301048984c71872a31c28fcc507208132a628691f887770eec9d842ab843a0aaa29ec53d1951290e2db8a42a4ef086c93b4f6b81663daa940c0bf2501435628990d48eff199c3bf4763805e1d8a207c075081d4bd609692a0873b0e7499243a5874a4d220f7c65503dd46ee31e91baa15300c485445b986464bd42dc53e9844a0c8c177503d8ac240f488553e782ee05ec70e53e5a31e4c3210ac28f04294f8e8c4930ca7c307648dd83e926354f7e0a084cc843f087c2ec8930843f087c2ea8b60843f17443348b5f0bae2c1c10f8ac30456427c82e421f8ba2174c5ad86390cfe175c58384ed169e1a7410f45a5899a167e83c868c843f2d8c2cf85a502821e7453a414f843e053a9eec21b03b50ac609780fd0562336a9edc0cd013d4f6601c81170d6d484e0ed921303b935562dd841883ab03e407e80171aaa075404c53d781964eca9eac0c522e54f4e2e285cd08394f460bf8dd0a79f03341f2929ca79b16d42e28252a797021404185cea793034421a4215851a008a0dac1b504294f1e8168145004544c609391308deb0a1416b86f505dd46ae33791aaa78b031404050e7a1ce18329e1d17704fa478a9e0c5f904cd4cbe2f3932ea77f42b431d85bd0cfd41762c78b5c8f730cfc90646cda0ba1b343dc908aa75b4eb41f653b98a1e4ee21f7c3ef07e617a499253bd8f4e1da42b753bb8892147426f53b9a082417436587b6a76f187431582b6a76b03249d9c07701314ec604a822d010d4ebe113879ca75b17c404c83f6a7571ae43a284b6a7531054846927f076a180c20c53a786da49fc1a98412a73f197414f8a26a73b05d47925347a68e16729cdccaf07114a9e07492a6a73317a42b953958492173a9c7c01701514e1e1f3809a872700ac1c986b8a5533c949548e788a9703349cd425b8a9604d4262425184a216f412d46c380ce0baa081c6c302054e1600b8098a6ff1354279437986960de29bec1db264e)) (q (ReplayFast.packedGroup 6 0xc8c14286410cce52b494b845491cb452c19182850c824184a9886390bce239499687b30f62413c4bc92950efe056c09d845f20aa2892472d1f722960c8ca9b932d0f62413c09e877f11c954de8a59535844a17dc18685b8a64b0c3499255338b2628daa98d14b06460a1499685930f6227548278227027a0bdaa97c2270bfe548609e879caa3b08942dc5519887610e45bc54ed803a0522915c0f30d7654628a5d0610d3a2964577832f15de54848a58adb08764cb428692078f6243f4903514ba65a1ecc3908a59221e125c567510f8a1e495224bc4490a36125c82a5061a0c2443c915914b29da2a6c54585d521821e7c83b951d29bd54ae8ef8a80a9db4184190910ea4231e943cf878b20ee4842239c647094e50641638472a297452c915864706462f445d493bb08760a1433387a50f3e1e2c83b85ad0282503a915d22b06422a6ca7193baa94b0c7c4ee4245837e09124ebc58f13ad48ae190914b86522a72887d06115da443c8a58adb14b2191c33094a52455452e3358a590c8e19848a5849f159e10e425395210aca07bc32a84fb0202481439e871d0f22506416f82bf0b2628043c48ae718b618f4a5fc0e50219452e98286012a41443e52c9061065e2bba06fc44909ce54ac06f50cb827a3d0a386c70d05ed4186a76914b297e443c865906129bf163c54b5061aa5a0c4483094dea1971124982851d0b86139c09d952f153626342ea90caaa5f47bca96c58f179147be14290c30f3e42048f7510fa97e54b454d8a9d152e443c9dd552da97e548c5e88bc922161ec4827813d0efe276aa95c3b909f14bb618892ed277552fe33386a303de13ec28e849f297e2a6c30d8b88a97f548ca5f95298f4a4eeaa93c13d230554961889060aa470a1418893bb0f3e42048e354edaa42548c5678aed0d4607bc3008655218613eca765523a2965484351851d03dd4b9e9739306aa43163c574518da31a1e4aa8fc31523114f962fb93e4a9c71e942c78a97297f07bc30086550a3a538c540514ba29613cc677951f2a4210eca5f86470f161c1c3a787a52a46430c576552382824d3e9a782f6aa4313cc5d38adb06224002a8fd51f297e529435154bf953652fc52c551f95b60a1454554978ede52d43d985a70f1548ae21d8aed0baa43043d2879f0f1648ac83b85ad15d2525c26454a5850a2bb42ea90c10f4a1d24a52941923be2b3aa52c2850baa4304161858f15d219548ef94a4aa3b10ec0f784fb0286132aa8dd36701f60a4c17f55198dd60a928b5c1010a1604fc895916b0995545e21c84a719d61e2a24bc659070e125ca8ad2b109411e8e2868321050a199c21d81432a1e13442d885ad210a1e8aa89c2bf28315446973879e8c370a1425384390c8e0c849028ceb0c35543e190828502861d52a86c641224d41e63c39079227952d633286830f6652d43d8550b898e148c24f8b8b094e142c7a8548d8c76523415b550989da4162832c32920ca4144996548988725222999c0772665541e399947b08c5541635d872f290d418e0f09062aa070cc486f5501873a0fb2a5bc5ed296d117e25384390e6651ec22f5295864e17fc1139294a9ff4f2c0a4533b827a0ca499d90dea22b10e425386bb222943d62ff850d21e953f6a3d8460924b17642eb8924a9f71e2c3a784c8a9f305fc70f508799d6421a645c33f1915424684887b2a9ef171412b54f586d20d629fcd3f727f2137a976c79f206e420497654f3a18219dc2f1831711e953c62fd857ea9df05a40c086aca97f0c44a5f51b5a1fa446c8da940ea9db11c43d254eb894612025c2ca39170a53a60799450a9c713ec238537389364dcc25054db84fe089c17a54a58f4a1e7c83b94a50c0207bc27d847116f2538c91354a58f4a1c84a6d94a529cf13ec90653bb862219da8c9c3b9277511c632284a708721c848c98470a9cb42d491354e382862b3aa70d41929bf163c5c254a58b1e52945c254dd864a48baa6dc58f17450d563d9877886a70d4c1aa84e6964f164c59343c58b9a0f0c1e28c670045536632b8636a8c719b432b851d2776037c2e383c528c5535e11285b2a9ab131424d54d3893e2cb45c58091094e3662a68c4f920b1533e06c849ca99b00c401782baa997147c90653058cae4c12a64c13b20a945968b28686a98f18ac34c54c58cb2486287ad0f52075530e2f794c18b26254a918c1430a1a48c426554bf8cee51dc3cf54bd8a1e2de2a5dc753207552e60f5857ea96f13b433f54b58f1643f490854b38bfe437aa58c79f206e4cb2a57c5f70baa4622a56c7070f664bb294bc5af252d52ae83c9226a34314348d054a9a796518aa4cc3772931529e31c8578a94b129c322912aa3d7129c8f554a39c523bd40bb8f8ea9430ed41f8549fa18246a42f08b26965710ec87e911b2856133c8da8b2aa93b06fc31c8572859b0b343c5549b82ca353a1c2c3850b01455628091548e7f1cfc91352e78c8e4b9aa4cc6010b01525e27d81eea92b1d5c3af460f8286183aa49c033006215e2203c407074e46e2a48c0c30101523e39987490cbe1844a43548d85b25062a28c43928a13e066b38f83079a3e02901c4392405522e1dc83f2a45715849155489894e521ea3d845aa90b1bc43d5448d808a453424680eaa90742d48d454818b8e18da830c28520c143ee14690fa8c9f198421c864ea0c3) (q (ReplayFast.packedGroup 6 0x2a2c4bc81c9234e0a2c48282ff241204ec3cf9077244e13ec0f794de947325e41608a3913ee538c8f64a39858225e40e491a7120a538c904497985822a74320897923422a2a4bcc641058207244bc89f7062e03cc33b87a50f3e1ea439990370d8e5144540849720aa2a5c09d94ef221525e68d3898d120a17fc2f18319066246221acc58f14710b060e483590d3a191c16091ad234e09ec4bc8b2b174e28f4332951b09e603cc624911523be2e22595c35903920b048d6862b241a13ec4bc81c906b20b048d6829320ea052c042869312f2072416091ad20ea04ec31990db21c6527c3cf9077244e45924bcc1c9058246b431594cb06b10b060e48f1f06b21a743238b2b2a3625e4279918d0cc253cc3d2879f170a546467182c102760c0417f85c504f618ac34c84fb24213f5e27d86988583127c83b87490cc20d643239227281e13ec2d681ef246a1aec0fe94e1144a0b042538fd699c719845168ce3129146364ab8a3d1cf703cc1898e9492f307241ac897905fe2e8e31594ca92f30d6434e8b8517462cac1ac94f30f4e1e9437387491786538416f897911ea28e4677c32b28d92f0e28f81ee970b477c1ac4b2b83923c7c1ac869d051642b417f85bd02762f0c6778b8506ce4a2c73d81d70ec6471416c91eb0f262cac8c68ba6a3d7538432a918a9787072414582ff027642b411885c91e3e0d6434e8cef170a53341b3928b03ae1d8c8e282d91cf62f0c32a94e10f2654b48c6d11b236a48244a44bc38cde46ac9538bc29cf717243378657254e4a6a677c1c9215a171414582ff06b21a749828cef17472e8c4ed4cef86b2072485685c5260a0a2c17f8f1f19de07bc34c861d06ce4a2c0eb8763238a0b642ea918d29c133be28f83589787114c00a905a97470d6434e832b23d50b366778ef5059a3f4a5c2c1c9215a17141ac869d0c3a18f434c84fb22ca10ec26587530f52430c4ebc59317850d660e4866f0d463c7c1ac88ab115a275c2f7822b235a0a4c2c7928d1795275e1ac89d7147e07244ac951b01e60c4c746832b13b9275e1ac81c90d463c7c31d91a7051627744ac82ff04da4a2c1b381d70ec60cac400476381b64bd43b180f90692272e0338278900347141a1876d1fba058473d436785160aec06d92d686b3275c0e486a31e3e191c4e585ef045646b483a8c6727c209ec3158635052619fc5c292e309e2508c98c84d509b206fc19785f721be1ecc3778721174620048438023281a0d641b392eaa5c717bc33f813b045652dc90f81bf291a191c3d987b10dde49f45168ba385be03cc1534b858bde07249f091ad04f641d41158f1f170a508c15581df0436474c1a44b858276191ca5b948d0f62164c93e8ba0946f02540a549cb83921a8c4eb8f1f0c8e28dc31c85e7265e50242b885f713960c0417f85c50b9a08c4315863505264b8c278927f09ce160427d94070d0601b43d98107098a1ccc24e858f1709272e0e486a313ae546c51b85e70c723c7c2b8932f2812198c3238ba304f618ac31a89cb09e21354197932d0f661c84975849f210e545c0798e8d062624f2975d27f2a2a4baa93ed0fd0876133c2d694049747072435189d7146e4cbc2f386391e3e15c4a0482fd0b8217344e584f124fe135493e93a693970724a8d8a370c7252dca468ba3139625225d1c43b17455236197932c974704eca9849cb945a272c18980f3065a3a3251bc1c92a3628dc2c989d4946f0cb42c98a371746254a830c0f305be0c4c1524ba381e60c4c74649d78d4607249df91a7051618ec17f85c1215a08c478f928b291a2e8c21d813b0c8e275c83095318f6243f4a88c50d0995275e14582ff027653343f285f720f227048a7865913ad52360e491a71e3e0a2c17f928b215a17342e485bd09e21354a46544d8bae09b4a268240a91b19bca06841d2a62104a5d1c63b299a191c276888d1396252419690610f6a1ecc37387490f0207940f58ba320b6160c06d8659291a2de28b2c593174126ae4d5850d22c9338e18a905319c654428f1c55f23c646a2a98c0c70101496616f827d062e4962a69c38106b15296149814505fd4b8e2f49493280e517c02d8022a52f04cc0d651eb893e445c8f58b88a46336840b28e98a2d3131424e514b86320cac8e85087a21e2892830c32d29651a1632c8384839341840e486851fc31a7454e4685a0c21a740e48685229610ec142864702823f842d684cf294a1d527f0c43b050a199c8b44685a0c21a740e48ba9039248c45c584a70872127c83086850c72452c14286470cce52dc7f0929713ba28fc113831f0612421a7f0cb8b094e127c4ac830d29a650849ed8fe10c16401a94bd1f70d0948c60e492310b1e2f2a918d0610d0a4cbc27685e70c72485e32c918b8ae249fc8c551698f161c1c0a0877f13b91a160e490610d3a0ebe2c98bc483930ebc8a581c91516115621d9230875f4184a98914b06464cb43d881c9265e1154278904f06460a141d7894927d204f451682f704424ec222ad04f26490ebe32087a2875748e45d141c9a0c211542c98a950c72452ca5b8329039108262249216839329a42eb8a950bee20a4415932d0f6a1ec436f904f036706cc482898d23ee45a44fb41b3844a0c34971868520e6510c17783ab075e06cc10481c905121b4a472c3b909da52dc31184de88ab452c472830905be) (ReplayFast.packedGroup 6 0x187432c927f0aee2f4a414d3e525e2144499688290b262594a39858f149125962eb85110f6a1b7c336828b13ee163c545863d260a53348fb8965012209b41118241118e43dc0df83669517125c5e949f78a2251cc2c789e89053163c24b8b36841306cc3238209065e2c0c33085d521821e9c3d2879f0dbe1ccc37787490b1e496457e8a0913ee2af42c98af70c7a2a0456c843928a25064a4480ed05b20afc2f582b30d7620a448f4a818a2251ca4fbd2f115b210e425394512832116c076859305b20d6c57b82b3237617a40eb81d3242520a60df85af0632412a104c82904122c0c55e91250b262bdc3d286ef24b2282431e87490e421ccc32389f715b210e425394512832522408080ed0b1e0b642da8475056e2bf41bb862b0b0127de28894730b1e2bf2104c829265a1ec488d93e50f661c8488782090b1e125c57d4829a5e220a45818ad90baa43043d287330dde4964504859315ee20ae2f4863d291120a6978835527ca2b5a3aac101094e10e432384fb0a7e495462d873d0e3a1e243c8951284132b5c8928ab283930da41f641b38eaa0b0434e8a9d0c8217dc0d98763151506ce3aa82c11fc21d5416088291056072418e85f7265a1ed43d987b10b261b7c399904f152a18e42f394b714d2175ca448a81041206cc52c4209858207244c68755063a4cb42c98a950c7252dc53485e70f6a1b7c393833d041227dc54b8905045641c404490a528f629a42eb83d7083e146ca068414952f0c4c4ebc22304da510a104c2c1039226343aa831d265a164c54a8639296e29a42eb85630f6a1d5c36f85f7067219a414591f7056a082448281bf152e088ca26903c93ab0c449dd813d21911d561608a9b03920c743518333131a29642ea917e8ba30b7c920445f89f2137a1acc43b0c8e129c8b542c18582117c2e8835903920ccc2c98bc5265e13c42f38ba9027e19bc2c78bcb213e180c17d92372a15117e0e4845f0ba30b041ac864703920c742e8869d03920c7432382c115b610ec67181c9063a191c1ac82c10ba22cac57645d195de2ea43338285087605041d5c75518910b061ac864703920eac16086390ba20ccca5b833913aa127c5c584a70202275c51f82df04fa03cc6688ccd2229275e596828b223a459ca00809d12b202446a449d586b207242e883330b1e125c5e545d193aa0b060e482c108bf0ccc35142c18392117c1d58647063a1a5434b8691159e199c4eb849f0ba2548c1608b8893af0a140e4831d01be04ec8f789db0efe1c1c377858f1792275c8f58a3c959f191c57690c30f4a1bbc390858f15d2496450089d7159e10e42538101293211d24ebc0df0c7a4634a3185e909f117462e889da88bf0d640e4831d15de548c5e842c1827a10e42538101058247621d5c3590392117c1d589d58392270634e833485830b0463a49ab8f4a430a2e8c99d2a4a27021d5c1c906b20eac22fc333075d0eae4eb81c9063a548c2c98ae686b3191c76983590756179c2f69165164e43d44d543ab86b23b4c5d381c90c8e0c744ea863906724cb43d986ef075617442fb93a70ec628b21d5c1c9063a4cb48e280ed0bee1ecc22f86470ec62de42c783aa93ab0d6432385f70b261d8c5d045d18f6243f413e8a2d027e143491343599da62e9c0e4831d06b2179c2e894c3265a1ecc37789d504fa54ca4ead0612a6517462de863b05160c0c1b381bf0bda179c2e881c9063a4cb43da87690dbe2c9ca61925101222754492c22304da09021acced3174e0724334831d25d618e4a5b8339265a1ecc3778721269e24949d38359092e421a9d3c2df01e6505c153492583920c7499687b50dbe1ecc14582b5238a459c0df80ed01b2117ca8384a3124a503428d8498924b270458a893d124a088c136809104814d3e0e4831d265a1ecc390873304f609f49a78359260a421a9a7c619238a03b4a7e52eba69e4baca998ed3174e03cc16f81c9063a4cb43d986ef054e0a940df831329820cf487852eb9da62e9c0e48669063a18ec14592eaa69f09f4a99827b1da62e9c0e48669063a18ec975c339265a47143d980ed0e6651449758bbf260b159410452eb8b262e0a971c1d923760fa4128523585be5062908c7b1223646a25d3c681066a072256dcadb174e13cc0a68311027a3cf28f5c2df01e60c2415251d9844e0a1432384390f161c1c3bf82ef02b644528c6c66d0aca08249e5828f029126ae0e4831d1355421632384a70a164762671c2850cca050ca878c49a8aa4d3a071c0e30219311633c82ee970b0c3ca6b4b2b95b6175486087a50b1e2ba4302865524722b3c285847092f3509ca0c4355a21e143c3908354900317dc9f142c1850a04ec88b877f18b642120e4c2c112f22a6c34e8a9d0c82072454585f70ec7143409f94ab0d05072616081c912f22a6c34e8a9d0c82198ca528b2b09da2e1424f8a81094e1d8c4fb80fb01e6200462291ad04f644523b1d4a50ec52e1616081c912f22a6c34e8a9d165613b42fb94a50c821d8c4fb80fb01e620042f791ad20ea4f8426a898d0662437c2c987b3152a5034a759506900329a448292f70626024469847639e3e1a7454e863b234e0a2c96b898d120a0bfc198826d251620040eb876296570b044bc8a9b265e164c54a4a39a41204fca72497992f20b0451c89f701e647b43d2873328a254aa51cc2c11472))))) (q (q (q (ReplayFast.packedGroup 6 0x26f244bc69f01172de4078808b177a225618893bb0f3e42042d2c2850642471a045c0f116f21a8404584f1087f4cbc21ec5931761022e0788b79058212ac2c48a351132225444b85ed0b262ec431c867f06ba25444e9830d0bb208942558589063e25fc13687090e0e1b7c3738a8b048608fc3c0843f087a022c0f485a48b13191c16f858925de197a5c4c31f1301286e21d8a8b0e9e133c31c85ad14352de6323843b13792cae07281069517179c31c84ab0e66521a524c35b22bd286e255843b2a0926f61908ce292ff0a1489b49798b26291242ccb4f09522d0242bc26d05c3108c2eb860c81e303c429282e11da51b4e19193e48b4b00a436981ae81e30c8c2d2832305c20bb407893e505c254bc4de4829877e144c273476fa42e2c2a388d21716b91c1621192e48b4b4cb43d8904f0c8e0a142d246d58e221b522d2c1410a1a1692170c6a10ede0b841918647050a050438282cd13690b86191932d0f62413c3b786a105c2215c42c9325125e20a431d92ad09e2164c1ae8b509053253c4148a168e0b050427f87050b490d769d881d925c608b498e834306b92596142866712c90eae0a083aa92cb13fc21d9496929f164c5a848e9834a44822dccf8f02c63682170c6a10ede0b84a5b863b0c72164c2dc8a1a85c30c8c99687b1209e253c4b286390bce0c8c99687b70d5e20a417091f71416108c474496586464fa4a9a8a1923ee24c24a7c323110e253c21185931611253e969932c91d3141c83d45b986464cb43d8904f27d10b86191932d0f62413c99287b70d5e1ed439385f7050a24842eb84230b1e15c449a835b23160f3c32c85b1125a0b842dc48878b262d6a414c5e70646191c14282df061252b4377949d05451dbe35081b309561dbc3db86af10510b862eb8423103614d42d882e09053141c821481b884614d40b183d28b570adc315918a8757199c21d83aa8b4b0bdc2d585b10b49206616f82a68eef12a4297476f8a0e1dba3a6c74d20a21dda40ac50f16fd1d5630a84ce8d8702446044589850a47aa2c3cd8f1ee605547984475861225fa1dbc0690d850b860ab82f681e31a040788323076e11d499682e10f661d249f28b7f246a28ca23ac32327ca163c91c8bb485c30c8c2c9932d0f62413c1708baf264a47dc4a743b78d0203c41db832305860b8499687b1209e04f43bf89c6876f0c8c1db82e1265a1ec4827813d27d21dfc4bf43b785c2164c1bd91f706464cb43d8904f20ca04f43bf88e886f7163c54542e18c8e0b821aec21522cd0b86142832325d90b362ff93ae85870cbc1aa41c98a2e4672078c0f103920b0c5728b0315b2175486087a50e424212161c6470bee0b3421d91a115ae129c284913d0f661c843a4912b28320b0ca5a42cd95c6082619793e4839307241978208839303c40e482098b1e48e457e41c98c8e17dc9f2876315c5068e2f483b70392008a078c1b3041203c4166832f03460c74a5293191e3e191c2ea82e10b0e43043d287330dde1c8492c8a2b102e206c21c84a70202008c22d8475089e0f0c1ad92c885c31754330831d23ca529498c8f1f09d20b8486087a50dde496451588171036008c3aa93f685c313a42ea831d294a469c85685bd0b8a4304a2d87a500661ccc390858f0b262de485e90a30086011446586290b110b36078832f1492068e19589f081e306cc4148b2b01e22e7c08084a7059a294414581a313e22cfc170833923ca3bd42a48ef285c3164c5ed863d0bae0adc8b382b501da25b40df9451012209b411187350dbe0902166c64705be09f44bc41a391ba236c27489650b262f6a078c6470baa0b3486087a50e661bbc39087490b0e49645158a13102a206421c84a728a250648d8835d0202495407882e10b1e166423a84fb14960ddc1bd83bf0c061c6420986a90a9a068ca2c45878baa43043d387a50e92164c39087330dbe191c14588870872129ca28941901da0b642c782b3056e06d430e863d17aa04042c3837708e9221e443888b163e27245c9863d0a2643dc1b381d91536251a166c5d50c8e0ee416690c10f4a1bbc3909259145610e42539255020213ec2c7847514960ddc217860308250b3627485d50cc2191c14590c10f4a1ccc390859316f24c448518145222e188c21b92d7299a06d41668339056e03b4950945100b225945c94b7989d20ee427d8541166e17a431e92732912222c4b24b37a4aa2e4a595c1b3105229242c7849717c12c9e2c78be0949317540d992f121821e9437792591492163c56dc49714952b3e11592f89493175486087a70dbe19b41458593149218f498291f7152e27ac2c7896715370c644eb49eb8b1e27aa54bc58f167129262c789f7892e2f52414c9f710524f9499687b30dde0d542c98b91149228a416f827d01e60a941538313037e251411585eb274e4b7c312911c9493220c440828b0c7a44742c78b97149214e42a690f7028a0d9c26c81d30c064fea524c28b223a18f44418881206605141b381d30046144c9fb49f790524f942748355265a1ecc37789f705be09f40798593054a0a9c5c88313037e17a44a285730456094c31291ca93ef220c4408a2912ca164c5c84965851640cc0a381450bd218f496c836690534f94978851108924cb43d988290e921bdc377864705be09f407985930b1e197c16982a7094603fc0df849b0932) (ReplayFast.packedGroup 6 0xcbc52e4c7580fa457262dd04114b912e62fb84b898930e841c44c09958e44943d486af15d230245698505084641b2604c671078e5342602c50524a52f9e03e8148974f435c9e44ba1827e3c725c2c69f15d12de62fb9178967f140c325912694371a7457e4a038d3e2bf24decaf9094e10e42ea90c10f4a1ccc22e845b0b2603cc1ad8a0292f31a8457d478984fa1e22495c64109fe4b2a46ec69d15f5226620f91429037085c0ddc1bb03e9201622490d48e9b04b484e473d813a4e9411883028e0b0e0c32d46dd86521d32361c15f28711a6e2f4945e820b0164082461b8cda4c122d7c64929e10aae0dc82aa88370b6420d45ab823e20122c4c309061a23ea28ad1411f3d101e2f18b848583145485142458d2e3c12045c8950115075e28f91c28117101c34d82c10956022c0eb8439048a1a742c48a288ac306ec0fe455da1fe07ea203c69b058212ac045849f03ae10e421d8437048a1a745bf84070aba1a5c26a8321219515760eb8439011610ec122869d16fe1a6c21b82c1093e12ac20384f907720bb427385931722158c31e85e90aba163c5cb455d8cd6180432a94a8880f0efc26f86970642406a0ebc08b0c8e0a140eb869b0582127c25584070622337a203c6670f1654a20ebc2450116075c203869b0582127c255869d0c3615742d7440783ae15842af824501161a6c160849f0956343434e84f90b562e445cb863d0bd2195430091870b05075e122808b0c8e0a1433387890e7a1a6c160849f0956075c203869d0c35075e32382450cce0a143c4873d01161a6c16084070d3a199c25581d68d371a7c122455d8d2e157230dc647050a199c51482df0cbe1e4c3c48ccd067216be1908cea8b570914333855d09f61a5c30d455d8a0a34420ebc593172218f43c486bb137a1e4c39785b50cbe117416c858f01da0acc5cb81d703a619540fa8582880f141490242458d861a8c1228439011603c436182c10956162451584070aba164c5c9863d0b1e2e642f385af291e541c16c80ed0b5516be58f84230eba16860d285348abb1a8c239c4ed075717b495542458c8e0a1433383ab0f1654a412243ab8d860b04255808b093e03c42d085ad1a1a1a8c33e867b19be0eac2398a8b0e4a1c14186892b23ee162450944738d860b04255808b093e34341d584f10d46337c33e8be70aba15842d7855f103603c432382850cce2ccc5ea84231a0a0efc30185cf13ca4a4c18f8c05174e545c0b18c8a8757022c361849f058212ac3518d0d19be19ec33e85ad103603c427683ab1516524c3a7869b113216241868a3506ba25421d5c6c3058212ac045849f0d46343427685ad0abe206c07883ab176243f434d42458d860b0425580f10c8e0a14333878b0f121aec36e87930e5e197c22d82df06b611cc528859317b609142f4863d137911ce36182c10956191c33382850f161d7440d91150116127c07884730b26237431c85e71379237659984230a6a14bc0d0815302be058427d900f1e7636649e7900c88e70a1433386470d761cbc3c4881b0d860b042f683ab0c7252221d5c4ab0c8e1e4c32f82df0e7a03c414289790c7652dc2c98bb109fa11cc1d5481b8d860b04255808b093e03c432382850b1228ac35186670956164c5c9863d0bce2a2c95587250eba23745c084ed163e175c4de85ad1036337a4dec4ab2a0923762f386670282286a361c08b01e21b0c21c86a1112a2e7a361c8950d8520ae18885a48d8720ac4de808b01e22de425388dd0d8615842758be1167e15342a485391a0a0efc30184950826429493f8c05079a33da361c5610abe26f40788d0d0d4214fc2a98b3f17b62f842c48a5123ee180c24a896d081e1b0a46ec667050a191c078808b10562de4253878b0f121aec36e87930e5e164ca0c845b05be0d6c3508245967e2f6c52885d723ee18f44b68577044a02441868244905720ac1888321250520ae4de84e901e22e84253882b0abe3434350853f0aa6236c46e8bdb21464c442c485e908a22944a08905a90572e840788647050a199c3c486bb0f261cbca0c82df0d4229442c9882b17b52e8604580f116f31a845cf42f786420bda4dec08b01e2191c1428667080e26f43388b79218613dc3d2879f0e661e2c84085af17422e0425383111a1a0bd42ab9475191d2de632380f10116101c333828523c62de45c08bb1094e4eec2c485e90f4a28d431e89e98e6652224dec0f10116101c32386a1137a2ef2203c43b08722e02045c89524723024203808b0a3a312416080df0276163c2558407011614744f4831f0bf21dfc0d287090e161b9c3578535083e182c93d860528e1312634f840698131a742034bd18bce524a593c69f03652b6e276919293ef04f42d2936f2061101e20386a30116125c56d89f70bae022c20380f117a2532459382850642460a5e8c30d06120c444b691f714a12b6e4fb85d7080e03c42c9828517b60c4454bc3212a4d27de04592f1080e03c444a8b3e880f022c07886a1058212ac2c49509152e163c4fb8adb0846101a5e4c06b2371101e82a849723ee259c9d2830d0122101a4fbc58f0b26022c07889f6952f022c0789509092e2a5a203cd97080e366244bc3112305022e5bc82ed112e0b0404584f3029a22544e8831f034a04f478d833f1e89022e34e808a974f1c1c3ae82f705de055c29a4ba18c8e)) (q (ReplayFast.packedGroup 6 0x188c30e81c5161a10cc5aa94cb077e147c273813b224a1e7c84089bb06662b243bf8a7a88670eb42f991250f3e41dc11a8b490b2a477c5af833308662b222cac69f0be508d628590b0838b17cc0e282350b2a181e34f8ba48b2b17cc0ebc69f03ad08d60e283550bb617cc86087a50e6608d42ca41d78c76188c0eb459596460d7c2c58bb324722df425291b0846b18ec311852503af13e40eb41c58be60d54a41922906aa46a414b850b0a0206c434f8b2883631e9439987a70e4e1da421d85db0cc20d7c3039251249e118422d81b10b2e165411a811d038a1b5425b45f38c762dd45f185f3177628e459e8385827e0e1251cca5d16020d545ba863b17c617cc5dd89bd179e18842c58bdf076a07243018b9d21c6142c51c896a937b174c09f8ac68be718ec5f18b7506aa46a43d486af0be62f3c0d28c05173a187e2c5849717bd17ce31189bd16ea0d5459e835f0c762f8c52e8b0111b2235431e86230c42187c30e91250f4e1e943b4873324a206fc2c58bdf077e180c2c0923907062e7421c91b108c212940768bcf0a26139c0a393c7045e173c2f991a715370ce41594a5d8c762f8c18883550c762f8c2e986750f3e42042d28aac86b3050c3bf43558c7a0d641aa8aa093c3147c288435586b218f44f083590c7a29745798227063e27541aa4a5d8c7a0d6430e8a5d175a2a6c5ec833329952a6e1ac863d13c20cac9f2835494bb0d6431e89e116ce0d54312861d14ba469c85682ff12ba171409d9209236a1e7c3d89077220a489c7eb8bd894bb0ccc5ec864d23410d661aa83590c7a29745b58a7715be26da52ec3590c7a29dc4db8a5d06661a7c5ad832b23be2d1424f91e523cd29761ac863d136e2b141138a7706aa17542d9c3110b6511c683b908120890d66238879f206e0d64996863d14ba0d64197898e94bb11c43cf903706b21e1e32086018bfe540a288c3bf09cd11c6861835486b30d645938355153613ec31e878706b2144452e84710956410c55c875a88e313ec25586010c3a2b7428e8ad108e21d748214ae98772139a54dca5d0a2212ac29283590f0e0d5431e86231536296c56e8497077e127c56884e70a0a040488b8f049537180430e808b151a125c541850508e226aa52ec4ab06aa2974280903894bb0d5486184ab0a021e7c83b87a50e6610ec38ec45d02a6489a288c4ab0a221d6438e84fb2085144628884fb0e3b0d6498187868a2341dc1aa878706b2180431e86250c3a0ccc17f813b2186489c3d284712996477c5bd43598f0e0d5431e8359036612ac0d2871d0a621d6c3ac904d0a222ec238ec50524722e4a288c71d154a125c59b43598c7a2a943c383550c46430c3d2872106b207245c98b37210a13ec8518bb086b318f41aa878721861e9c36f89e50a22180c1ac451196662a6c4b043598c4a18f452e83550a2204ec5998385176244742f0878721861e9c3ab89e50c3a0d6420f8af90bf21834135929104a10d66312863d14ba0d54288813b16660e145d8911d0f0e0d6430e8ae906722be412882b32656026a57cc1b50b052ba69ea8513092922f617d912f2846073c87c45118c7a29743c383550c4a47ec18189610b8a482452e8aa5117a22ec3d2872115d22ec487b84fb0a222cda574c7a50e422a94842923717250e16a1590b522490d663c383550c7a189430e8ae915ee42b417f85c506b20e145d84ae98c7a0bb452e4359954a16041ac838717250e168d38961215a08c478f89e511765294552838506560c645c98805a22e4bca3c3c8050f0e0d5431e8ae906622bd62ea910695d32a7c56fc33127c92b4e013802b08c52016402863d28252b1e860850129c92ae688d93ba900b2c9c402808b0c7a278e2c78a9e900b12ac1aa81a50b1e201430e8333215a171486186990f5213ec92b49df866642b42e28698937b144c85147878c7a163c4ef43558c7a18ec4f1863d0c762b4c5e9878717b618745b48bd7137a2b1c34c835503662ae42558521093e2e445748adf28320b642c18af5264206d41594af59de60cac5514ae982022a8a56fc7910e3a480c2908b9095a718f431d858f17ad2b1e31e863b0f0e2f6c5eb86010b1e2f4a55cc63d0c761e1c5ed8bd716d20d540d9861d0a022ebca6589bd86662ae23c3c63d0c762f5c5b483550366278c2ff837b834a141c98a43558c7a18ec5eb89bd17b62da43c38baf15460cbc1aa837b17211e1e320850d027e489c3a987b72466278a2cfc5090b3e1e1a4dec63b0c7a1a044de4ab99546022c57a4a5d954a022c57b4a1b86c64daa4dec69f17b525e62c7858b17ad0dfe81b9232832f0dfc574819712f10dfe0d2837e91bb543444cc42320f90dfe563837f09562be21bfc80515fa0dfc2988759206e316a402c19711b90dfe0cb8afb1436141c287850d15d22b4c4028ade832f2b1c4de8ae9032e2bf4283837f15f212ac320919886ff26f40d28ae8832f26f457481a5137a2ba456385d521821ea4357879f0d922be42558a5d1572301429a853115a6107c27d85010cae2b7c1df90550c0a477c224813b1132104c18e80a122e60dfc0cb806701fe53525c2c5012451280e3028412937b280c5698a5d157226f45634a0394ba2ae49788adf158e280c286904715f1297656391250f3e41dc52e8adf207614342808b8515f929766048a03224a1e7c81b8af9265a) (ReplayFast.packedGroup 6 0x8ac09d815720ea0cf419f89d920e243c495f81b50eca395472b825f1b7109d611a8bcd0d3a2f3c54c864d21c21ecc37781c5147609f413a813b20ea0cf487881bf16be03cc154427583b22f0454c85eb045619bc45388a31b5209d419e8f1f05fa0a4c9468bc703ea47444ec4da9846a2f3434e8bcf1532193487087b10d8a071451d822b20e202240b680f316bd3436a5b8b5f24fa2e923b2c0fb26ce49aa307c235179a071451d869d15322f3c4ec827d0c9a18043d986f705a20b4c0f58101178e48e45c342359532341411a8ba51532071451d827d0cc217549f29177179e1e943cf83330eca41dc3074235838a28ec18b8a9903b22f042b185d51a0a20045e782350c0a4fd2682c32b13b122f62f091768ecb195c32a8b8726862f1a307c13f29ce132c22091df170d17d62f8909e8bbb40dc87041d9953217745e781d9165208ac2fa8bcd0bde2d7c3079423037e49443b28a8113b1183e2fa8bcd16be2a642ee8bcf03b22ca4115830113b20cf488290f10f6a06fc3b492508beb2a642ee8209179d17760ec8b290bba08d619991ad0c561a745e68b29038a28ec8bb879f20ee477ca658b87046a2e920e2c4cf038a2f02267d1fb0516488ca1b9166838b071459481d98be208ac337909f0c1d071668288a3114e47ec2678ba5028e051487685d7078e469c18e81b1045617bc95688bd2846135c2fa8695037e07645af91ab179e2f0431f81c49a0b469c18e8bcd06663432267d1a7063a47ec09d81b1075a34142db85ef0bd62f345e091a90f3e41dc2678437088246ac5c386571a1b2a649f28bce9a0b175c1e391fb02760a2c451907f037e07645e092e916bd33de2ed910699d748cc4ec4ce38cda518266fc9bd179e12945ce4cd183620a2ca66930a856306c415a82b1057522f60d8828b299a22f2666c31128ed32a60809242991f0ddc9434c8b9c0e063c7654c5b8666477a4cdc08b13352b5e543808b15ad22f645e91fa9813088c09e830d05e5301609e82f497b726f48aa4b69877213a41f64b3781124af2593c7a522492bf60458a9295f70c948bf48bd917a469a57cd23916992bce1a182b295a306948cd4985865e2612563c3310652268a55cc331065e264a540d0372209297656180f114e928e6286850f1681279e83b9196937b12ac0d943818702104a4b2c6230c3a4b6a1aac30d121906c60d8859306a9225e198832f130d1eb680f817d1c651e8e91c81968f1f141c916477fa1b2447a345c4a524cd18f682a8b9c85e70c94179463b9fc6388412f8fce8c27053494e822b04ad181e4c88323134117ce065929c88bf140478e435988760d7c23041c5a44a4b543b241b1838a06c42fb835927fe0d5431d8b732422437a219c311027a4624309918286b307140d88a7b065a26ea0d8c45f036207144e78359065a2a421acc1b108be0d642198a9088bf07142f9850f0c0e0d542f984fb0c46117c8518b87092e183e2c58bc68c0f071428385f288bf17cc27d863b0c46181c1df845e8c0f0d643038a81038a0d548d4879f206e162c4f39105154d181e1ac81c50c0e08245424607838a143c2f943598be6071431d835506b2143c5cd45f3838a1a0431d86a30c7606c42f98bb9038a17dc1aa921103620714341864d152117ce0e285f706aa18f431d86230c3a17cc3d987b10e66446c2899057214646a459d835f0b160d645ee8b9b0c0610e42c08461073a15442a68f93092a057c8528da88be71a0c326864b0be62a0454245f38d5a2a9a2cac5d306be0eb481d84230f1d06c60e281b10c763b4a22ac64d12c90d662c5923917b906c60e28359036229ec56f89ba83630d541ac8297038a149422a85f723521e7c81b913d03622a1453681c9274511560e2832f06b210ce9f281c486b318ec1aa81c506b2188430e8b7315562bfc21d85f70c9a27b419684331676143484587b50f661b9c390858b17ba180c0e49101173625a40808781230a11e2219c9ed21ea2dca1acc35908aa29ec654868a86b32dcc555864d0f45075e2fb911e838b183c0eb85f306aa189430e81c50b2a2d7c21d91a90f3e41dc8408359241a13ec265813b02860bfc575435986662bac4ec835915310b0613693c0838b183c2f986070c4617cc0e2860f0c3a0b04a65851f063a0ccc2198aea8c1f075c2f983550c4a1874307877f299648348ef8b5509f62d2422091a90f3e41dc265813b02860bfc564477f86aa176c1998ac9137629ec36ac2270b65183e0eb860f137a0d52307c1d706aa46a43d486af0be6187430794cb23be2df4333c1a51809183e2f983550abe0ccc33384fb0a3e14845708a9116fa10e4252860e8ccf17cc199831d03ae0d548d487a90d5e10cc570858b032e069424b8c0515a910ce1aa81d7038a0ed42ed86230866273c4c884e7050a04ec44b443386aa075c2ed917e83af07142f9863b0c3a075c5dc84332995183e33382850202194c8ee44338c76188c0eb8bb905822f341dc8b7306aa0ccc57f89ed1556147c273813b034a1dfc38586af0b1630145ee84971735075e31d89ed0c762dcc30e869f179a140421d8433241a0ccc0eb44338c762dcc34f8bcd087614845cd84a522a9075e57f87ad1555071631d81c513da07142f983550c762cec5b9861d03ae2ee41d684330a32477c5e68b9b08464602219c31d0666183c57f41c58be6))) (q (q (ReplayFast.packedGroup 6 0x15942b49322986715942b3851b0711232e6508459186520ee5ff8c0708b22faa3f9c83b119607ac3f950438ada328261bcc3719812e265c48a08a07b2abc4fe830b14c540ee5378b11167a022c55e4fe18622247a692cd25013130be7f0815f02aa30ba6d4c5630ad236a281ccc7f046e320a66ecbfb19b20f3466e500f97e231fc11c8c7aa00b097c0ce4fe1a27e30c27ebc21703ed0f861f0836e890f15942b3848707113f3e9ac8c7a986f30dc22c8cba9da7159476985931f27162c5ef4ed38ac61594a098bd89b53086c0ee4c5381c2314a6bdc29d053e3ed2657ccaf0149355652780f316e934365278a450b1a292a682c1b1299a453a675cb750b262daa657c1b316c52f3e1d390ce979b06cc0524bc78b6a35525e0c31310252e9632084ff137a279c9834b87937a197a5afc42f08292ca6022803f0aa61052575c435082909d61df8274953318141da841c94770c5c8f69485055127662f581d127d92556063834e914f010402284a0914b45ec35948a38c564312450c5f125b9113e876866d036218dc22792fd00452016314920c89a30ec42684779820e45a21a8c3b507c20d4420b471581861b961db83488db70cbc19889908c1f14042838bba8bcb13b435145e3a96e189417e45a58bde19fa2ced231200115ee094924488db401474a84592019110e35080a481ab17f406a44218bfe42ca1ebc665087648aa1e8c5ef045649b433f43838bc6547a1bfc15f1b290d3e054917323e10cde0b88e2a84eb181420e42358bae17e413687852885029611a8bcf0bee029457582752a422a6213ac0a515d6089c4ec4235846a09d2179c39f071108d60528aeb0622175411a867485bb19b4a4084e685b70c240a091b284eb1a745e642358f3e42042d28a988433089c17941d987ae168c1e841c586464c3206ac31f12fe07ac85b8264814b229c45181c512aa08d40ec92bb13b22a640528bcf06661a7417f8bcd05160b6c51d8337062a1082052ca9913b202945e381eb0bfe07144aa823504ea1ed43738780814b076495d80a514760a2c18185c501aa16140f3c1b1036a07d410c82b481ab076454c80a514760a2c45188a7036253145c381010a1e27642ff82750f661c84326837e814b27642ff82750f6602945e0855f15321934331827d0f1603546578659069e2e1a06ac1c512aa27642ff82750f6a1b9c11a81e50f0102962b5857b03b22a6432689d90bfe07144aa8223257608d445388a3114a228413a87b50f661b9c3ab872105ba28ec0d8828b298a0c0c5c385c50462143c08085d904da1e04306826703ca07a40f383990b3a02942c283830e2a0ddc011847901aa110c002437f86ee11e41a7c43916bd0b7654c827d13b217fc13a87b30dee1ed43ab86e70ad615ec32681c512aa088c11a88a511421764136878104ce079c0518603246e2e1c08082d305ba4d1c3064337a5760bfc18086250c560a4c2de85c5046215c42c08351004509d60ec8a992116143c2868b8720aa2e920ecc46d037e076413a8ba5046a07144aa8333179e2a644ec864d044617fc1a7833701222ca42ec826d047e183c36d84fb06fd0cde2f281c504ea2e940a281d908da06d41998bcf069e0cdc4ec85ff153208d428d860f91ca4f8c5e645e5838a0d3c4ec8a9912aa2e1c88b81011a8a4f5c1368ed8866f276454c93a51af60cdc0f58d8f178e0b2c6a28497222d0d3e0e2895503b227641118333179e2a64326846d037e09d45d28235069e2ca42f2809104da090436d90370dca33ac3c0850f03d62e1c24b8bc688db076417c8275174a05140e2895508da2ca49d280910c1e0c4c51d81b10ef20ad2307ca99066e20148fe8efb0c1d20166c78d73056634c414f8a3a866f45bc19b860e8ef30ce40ec460f9ace3514080817b170e146c6ce446d84ea2e940a2846d147616be0d892d688db07640e28955062611b45e081c313b209b419e8fa288db076413a8ba5052e4d9c5af80f306660ee417d88a3114e05140a390ed0cde17a42e781c512aa0c4c236833f1cb511b62368dbd08222394351446d82fe05dc74b8e390a36445a1a7c31906262f342398a3a83b311b413a8ba5038a255478f834f296e11cc31c8b5f26ce076451d434f9e3e16bc54c8235038a25544538b29274a02446ca8313147633444ec8bc703fa0d3a236c46d0d4516be54c846d179e09d45d28235170e445c28781011dee135477a446da3be2a640e289550d3a2f3418c8235100a2e1a13ac275179e131c34e8bcd038a255418c8333046a1096279900088432f1c0fe91d0869f07ac6be42758a1a09d216dcbc11e3e08d40e289551476078418a81c31f5d09d611a82750f6243f409d922716bd09d63bc8a98846b341454c41d9a0c62f020e2c235179a071454c869d065e2f3a0e2c1d9178208d45e686390bd6071451d822b0cde229c45188a51142183c34e8a99179e09f416d82dd0cc619342fb90e10f6a1ecc3d886730eae1bdc6d48d0d1652175c13a826b067a183478f82fd13b2108421282930d524a3438c8bc703d647d42d782d7069e11b48554275846a2f34878860f1b52071451d8275053a07645e0932f0c721a745e78a990c9a43843d886c5045641c40448167036a276413e8d0d214a1ecc37b84f10eca0efc86d8603178e07ac16b81771b7536a630781c5147609d414e8235179a) (ReplayFast.packedGroup 6 0x151c95b420d815e04bc03a80550ad2158c93b8c170ada0e7c1fd8c291856121c6138529184e0154106845901b2303a106c5630a9a2d6a03ac075015602a2097c0bb017a42146188cbf00ea152c66141038b8e16fc656405582060e9402a820d025e015410383a3041a0f846508c3502be2fd2097c12f0ac615a493b8ca119490e8e02a820d04aa04be6508c9480ab08341f08055074604bc9508c7702de036462e43a380aa311c1f081030746054c63b872d19f2301a396c05507c2057c623405587c2015429681030746412c2b185670e5a304c1b7806b02a630f40af929d1805304e08183a320960f8429683e902be300a396c3e100aa14b410681030746412c2b1856726ea4d7409790b502aa300a02ac1030ac6159c02a83c706e501561d18103209641341068c1318420f8409082d90206412c2b1856726920dcc03783e92726310402a872d0856300c0aa815f216931060138029004a31f45f54c2199423082609cd030205083608183a3041a31041f08c13209641342b1856706e60e741e383e91802301c6018bf9007a197429680bd193203645f580270e553266600803d180e189c318849d17da11ac43d93aa841b17242b185b70aca15a40ff8213041a081c64c8ca727160772620ccf507c2304c08183a32096413485883e1016a0094081856302aa0e7482585630ace4d241b9806f078e42d4395803d26ae036462050b598864a846394cf587c2040c1d1904b19ea057c9ba50b182be0f8267ac3e102060e8c825934900de4a840aa8c3c87470f841d18c0b02c6339263ecbf304aa2fe21d1c3a318fa0f82667cc7902a6312a63ecc4b02c233921d1c103074616fc2e38c7d18aa4cc4656c045082d30fe61f8c7898fb31e41f08c3f82ae3392618c0bb016a2fda610c03d007632b260fd0871a01304e0908b65823e333a35ac0bd16c90f8608186b518260f8406185bf0b8e158c0d685590a8a0e742094a478ac615a48e981de81df03bc2c98a4698271ad461f810318260e946138c0f0c6618841a28c1f056e307414e9364982730a42b1856726ba4bd45f48c1302ba307a35ac103187e305467a93831912158c2b386b501722fc49ae8c908d6b30847eb8c3118fa00ec644839918f6083401490b10d6a1b641a18c8118fa08342b1839d01b2411c94c8c4ca1630e94646811701b23132618cc3121622fc49c193d5227d42c685890a49843308467a85630ad24e0c855927718aa42ce5f8936d1905308612a8c31192230841f490a4948f159452380ee8df71bec0524c9f8a86327a858c3e91921421e687846b18bd418e21c84609a07158c1ce43e180de4d221d1c5630ace0e8c1f04cff867e1a6267ecd0318af33f4233846918ad33f667f846f18b933ee093924499f3158c2b3807707d247349a64cf5a096324261fc103187e0e8c9a44cf3826a06b2674c5c90c66321619f82fc98df16fc2e38416987f028408185bf0b8e158c1ce841698432fc40b28c8297ff16fc20c41f983f232c20fbc3a1090d040e67d8103218a2ffc63781030a7207dc67e4bff820614e485a438b8c4e18c402080450939070601f920a8207040c61f8bff190a04b40e0838b0b7e171c6104bff820630fc5ff90b099b303240d64cc787ca13e2619c3a7098530860d690d701a2030c619841697ff040c61f816f02ee31bc62a8c208df7158c2b28bbe8d9f1b3c04c438b99f613cc37d8c85020630fc069886d17fe4bd41c546fb81a6040c61f8cc717fe418c37d4cc987ca4f6a663c16319b121b60648099002e3bea37dcc6f02ae33620e0ccfb19fa040c61f86fb038221b41008cf90a52321464fc12d217d21b637d86270c6218cc31082dd07162ffc06683e5013e034c27a438b98de057466c41c199fa1bec6648103187e189c31886330c42070416e8c5518420e2c4364c55807e331a436c0a119fa040c61f802f0b7e171c20e839f040a4d4c898817f19090e2e0bf91d3190909662e485b704b108162b2856705e507066648cf90df633f40818c3f0c4e18c42b1856901b213cc6558c550716126c0698bff007233cc08b820510da2e0c49e8745011a1ae40ff81c103ba327a664c6fb020630fc65dc3a7271932ae1f284f08df7040c61f85bf0b8e1bec642812d035a030c20c46fb99fa07dc0ba8c6e840b12d44de84b683ef040c61f802f02f605fc62a8c210082314a081d0b30206154467d4103a10e2ffc06490b7217a32ec67a8cc902360cfc67491d3035a07dc09381351956315467c825d058a081406b8987131a1bec2528102a18b154464250bd868e42ca85bccf519920a7466c4cf599ea0d14642833919d206040be8cfd0802308285ac17519f933d685a8cf5197542d61a090b3990a058466c508782ca33621c5c38b0c4e18cc31685650c4233e41c89353210d33d63058cf499e711942b2856708d211bc67c8c4919e51ace01d82070d6542c606c8c54a15718cc31082b7251d421e8a88cf2a10b02bc05d8c1aa0db0b7c48d5065a0ca05bc0b88c1098d731ac6405065989a060c60a4cc7805e15a42b3807d01b6008a581cb0314a20c445044b03862e0c245814c6ba68231f261cccc71902058463593311871418e9988057276541862e486332395416e5ef8aad03d627ba823d047190d41361cd83991a0d412e2b185672689411e2be8c7ca08b176c9de91a89943)) (q (ReplayFast.packedGroup 6 0xc246998a9b10251b4e41c884101e2233a368c27f2529177e017803115e6513a2c8c1c50fde06bc3f385930fd9159e018803328d107160e285670faa1b4c3e945678b2207160e286b50aaa1b5c2ef87d1062a159c2f486d08bbf071435a85550dae00c4019870128d2177a380c1c50d6a155418c86d78baa17dc3dd87bf0f7a1934196831723111b462ef87dd0fa61f443f3827d01e6070c51d45dfa2c61e7c81b91050fea4b3441745678ace1f742ef87c28acf19dc3d2879f0dde40dc2b385df0fa61f4492c87ec8bbf19dc3cf90370f4e1b7c0188033220a088c13687f50bbe15d441745678ace1eea35ac02d006208ac98d41c5838a0cc49f28821106a52c489241c5838a15543e887d70fba44943d28749001600c401980630fda164c3f381f50fa60b7c2c794190fd61f7c32c85830b6a15d20e2c5910fae1f54892879f206e07122c8c42115be2072210c5d506220c9c21041c5838a1f4a2bcc3190ce9159e88287be8843089c2104555805e00c42a3c1b120dd0f2e1e587708a8700c401985e90af114f60d894cc897b164c40144b58b2622e2243c03922c111ae3089126886313fca86442d9f5a3a241508ff48837163c45843e184763ea21d2c18b03063b3a1d1ce0b030e37221cfcf5505423dca1c9cf1124b63b0a1bece6328fa3c6a1b2cd311cb60554724434d8cae4a221a0c83d035e2102106c82f035e20e20eac8270ffa0b7c44941c19072204c16f88ce835f18e45e8414f806e377c2c883fd1e02053c3058ede829f00ec76b80371bbe31846318591029e206c1a6414f80763b5c01b8ddf042e031413c824d1a9a3bbc0b183471d9d04ce012803726c504be0598392815749bc0d88cda811f091c8d2407585be45b2029c4f915d213ca027c05300ea1564027807501564f6c1f2840f011e04ba055c053015633cc0d7814f00ea014c02786330ac615a43109353040a343c6809087038249dc15a937102662d1a0e0c053035e053c03a804f015604bc2db85c904a618cc31081c1056e291a0e0d0a5025a10b40ea41af81a6013c6638074829f0d14029412f998602c4614407580ea023e1a3805280eb013c055937919da306c0598cbe80a7013c0288075009e014c02893cf1921014e0278051011e014c8328c64811f023c028804f002e152c648408f80a2013c03ac0ab191202cc9bc8c1480a700b42b485670381013e03a80b7009e014c0979353040a053c65e8c51016e3304235805118fe02ac9af80b700aa0d6c61b808e829f04bc0299353040a01d40568051015601541ad85630aca053c7eb8341189a30546469047190e11ac5c68fcf22e60954617414f825e014c9a9820500a23f5c0a783471902159464690470cba2a9a0a7cfd7068e31aa099c0550ac6232c22c89bd185a15b45c7412f825e01d2029c07500a604be05c8051191202dc1a38cbe80a704bc03a80b7015a306c1fe8053026a0e9c02786270c62100425084bc811f023c1b0412f868e014e03a80b7015a014460a8c7f08020ff40288fd7208e321c01f8c4d074e02ac02a835b0c4e18c42b18565192612842378b8d10ee3f3c0a7821b215604c45e7404f80ea014402780530aaa151c6484053817201442ab8c88809f189c318804f0a2e126a027c07500a204bc0998053035e013c626854f18bd06be646854f1a1d014e02a835b0b8e16dc2a683f4809f149405b8051009e014c02a85630aca156463f8c871fae0d2c235904706fa2c645c6871906be1d0c25a4133825e01d405c80510b7e171c6448d090a76104a097c075015a02e402a820518b23094683840d1a1611a40c38c7318aa310c22c8b4680eb01d4600805117e204cc5f480b1025d04ce0288bf107fa06ba03acbed00ea04cc106819117d10836028931317e104ce0c38bee80eb01d40288bf1181a083460180bf17ee3f5c5fa813306ca14ec605413397d62fb402a835b0c661884099813521562fe441d8bf305720a7c4fa436580a22fc405581ac841b3034106840117d10836606807517da01445f880b30162300c5fb820d073e0d94605439f97d618cc3108133026a4d4c8558bf90572301c9cf8bf286cb01445f880ab0e0108360598c03181a01445f8854308ca11ac6038135186506be60180bf025f0d1c5fb407580ea300c05f8bf700a20d1c5f84125825a1c0203ac05117e2049403a83770b7e171c27d841c824b01445f88bed18aa2fbc0c38075993e3032028c0b5015e01449c98be900ea2fb4200817b181901d605a8051025e4e4c0578be91fae2fd41fe8c010afa049401f8c5300e9049602a85630aca00c4458856d17e501d605a8051015e2fa49c98bef080205d4606405180a201d435a4051815e01d4106812f0ad2158c93b8c17005a16fc2e3841d00a214f401680750ad204bc2b19277015e305c10680510082308c02a856d00a602ac3198621184e0e7c0d78c19042e32840398c1d024a106c60741af80aa0d2c2b68c710e361b4436b81af06ca0a5c22c9083181d0e7e21881a90df501460578c2300aa15b431386310ac6304402883a70862309c24e846b03522e0a028c0af18220154097856d0ac615940288c2726a611ac5c6857d1fae3062028c0af182201542b6812f00a202ac2b185651fae3064638857d0e3e22cc36c814f25323072106c0af00ea189c3188205073e0fec614820d0936) (q (ReplayFast.packedGroup 6 0x4400780130fca12f444f86030d0912f632490f510b5106e022803f076a105c30190590812105427d83cb083512d63d890fd1709106e44687e5113e216c198843b240e1e5a204c8ad08120694301805900ae010c0d687f31ec1102601f8045082e0efc45683cb80b2015c01f8041035a43440d29128879316d42dd8416868305f40c78ec8862b00fc0208eff1c5e05dc299430b82fa05e46ef42b999e23e7a15ac42f22b6105495f92b2847f038497f917283ab104420485ce838f06c415c41c58252041c085849301c9070608b81c6836f435c26141af8ba61754551415180ee13540a541098c8219245d940ab826202aa03ac5130bd2512495f8b5e80cb098412f8fd280c73854706825d1c5101862ec822304da08fa02fc01b02a100ce0d882b4806301dca12929c805f293c58081b105160d9c181402d8bde094412b81b703bd002e19c91ac801337ec7ad825f1ec9001e003800904f614f2004c0330b26002c01780090066176c3f68835044e0c7c622830f0e021f2a005c02d107e07144218063001607d4019858d03a900be003802f00620aca019c00b00c607d400381b1038a018402f806300ca1c7c87488b728a60f22016c555000d00366fc82631eb100260038555001a06bc03a88510fde21041138839005a25fc38486df289e1f340049442805b06bc420800d005a00c4128830d0f9900360038109006646ec006410984d606bc03a88510fde001c3e68555108220e4111830d28861c0c4bf4075800e06c42a1800d835e22e40d781c511b6002c03181f528a6162c4624007838a001c3f8800d108606bc46d830b068100360e28007035e236c2ea83410fe217e403a800d115604243e786b510a6449421190e6821306bc0e288db0baa1fc42fc9053259a1e9c45d87570c1a108c2b3885280eb07143f8826b04da513c3e7400d835e071400388db0fe20d04030805f005a00cc0318065001a214c21783b50d6a0fc43e785e9062a088c82986e321d100360e2800700c2017c031806511aa00340e281af11b6175433087f10bf20d0402f802d0066018c13c87cf062a088c8298cb51fbe360c1e587a6801b08ac63385eb0b2643a2003c00d000e1fb2006c007001a09ac136944f0f95001e0068007001309ac0d787430fdd001e0e08341001a09ac0308009000e0ccca2791df0f7604243ef831520a61e94377834100c200b403182eb0fa609f416f8101054608e46a14007800e017c05481c1001a09ac1368333289e0d04030800b00c607d417587bf05be0cac03a430b8baa53720e0c00d04d606bc016803103821fbc13682510f9907062ea8341001a106c13e81c10faa0c2c54b41c18baa106c135802d006209b40e082510f81106e3e994dd1039070618f922e80eb386412f8fca801b07042ea800d063a0d0403a841b06661f4c3ea827d0616549a20dc5d5063a48bc0058063066607d42c781d5a8a6065a03ac31d0fda48bc199883e801b00c4019800d0c3a19542bb91df0382175486087a506820f2450d883510fa230413e864e801b1814003805f0152483427d94cb0a32477c1a081c1001a21f4412886f10d201d442a400d80c200240848063001607d40ea8441001a01942ea90c30f4e1e7c3ab907709920ea42d4860d083e4e6c20b41d58fc6075425a8826838306bc0e081af0fde0184004841b0a4222040848697107212d619581011db60d0c771441b835e001c02f80a90fde17e4030800908360c741998839020e210425a88c50caa1ee419c8dce896b194437c441b835e07bc467858f11890d0620d87d1035e204c0e2881700c200240058063067a0ccc19c944f03ea1fd408387f7068244cc7e1441b838a205c34f87ff035e204c40691df0ff6141420d865529961ff488c87f90ace12f220dc80d0b1e202206ac22701a90f262c9841a835f1a740d7420d81e612ac75141af835e071445d859311a907161e4820d038a12d440685ef18ce08ac41f83090b220f2410681c50bde319c115883f064e1714110944f04d612d440685ff0da21e3431f86490e124334460420d838a1f2c2c8826d04190d0613687bc841b12d40e2880d038a1f2c1e481c5041a017c03182790062070c1898fa2841b06bc45b41c5896a0f240d7859100c2017c016803100c6083417581c504f2164c3e2880304da0b7c7ed8fa1047a36020e2c20d01e20f240e285ef18ce08ac1a0420d838a083225ac1c50aaa12d42ba820d8b2608322bac1c501e20d062c98340896b15542ef85910bfe1f2c41a883f061a54721e4c1c50792155436943c9838a15d41e4805f0062018c25a87cd04f22f047d144b5838a233c0188033096915d60e2859104d61d0a1e4c1c500be00c40198063079209e446784b58b2622e42f58574879307142c887430dae07142c888cf07921c6c3bd43c98e5a07142c885ff0cc600c4019860d096a159c2ba87c310a217ac1e683c90f9a32e43b9472d838a176439647c390c61cbc306858f0ace231442883cd240248e4440471f806200cc2bb46d7838a1644017802d00621b5c38f83430566204c3b8c2a1053e363a38fc1c50e3e1d0e136872da89e1f3238fc1c5005e00b401882511b061f341868bc10a8e210238dca8110711b5e2c881c5005e00b469886d7108215544098bc105361f3469787018686513a36bc02d005e34c40e28031064e) (ReplayFast.packedGroup 6 0x118c4de861f19bd1c0601787670ad616be34e87c4805f1f0c34e86a1195e108c2eb8701144226fc2d785f9005e06fc3af89388e031a8434e8caf0f86108c2eb8701149e27bc2d785f9005e06fc4b5875f8122088c136878504811c0601787c30d421a7465785930846163c4de8701148a292c31c85e70b421d743999489092e28aa380c7c30d421a746578593084626f40d885af0e0206fc33e87c101221f1c3af85a08f8f175c39386df0eae07641e9835b0b5214f48af89e48f8332bc49c88fb12d61f14211828b137a163c0d2853512ce1d7430d87332912251a017c7010cf619f43e186a10d3a32bc1e3802f099e28845278423137a163c0d2853514961d743999489242e28aa017c22b0f861a8434e8caf034a00bc5228b6b17b20a2c85691fb084626f4005833d027614d42b390710eb603b404486c502cd00be34e8ceb0d421a7465781a50f86164c115869d05da293c017828b215a47ec0df800b067a04ec928856720e21dac07680890d8e059a380c69d265e1c043e292ad0f811f164b0859312d51c06350869d195e1f0c0d283c7046602443e28d6f27124e9438047c5a65e1a841e3869d24ca435c19f8375277e369c510835f14891f0e34e87c314262c440d8828b14de1a845968b3d034a163c3238b390c362c7c2828ca88f871a742768473265e1f065228593149d16be14580330b5e0ce4a52478984da50b43da474780de47223a2cb8906460cb44b84249819a092403dc07b270d1ac632084ff0d05169e2d485a729f51a6e2fd84ff23211a362fd84ff297512fe08084be8ce719342fd875309fe198c21d84c90b5216b434687890f6117ee27f87b703ad178630c82f0856b0e7415a457f82460b922b7c4ab290d12de846841683db2e4c2c98b9c80eb027404f801724750136012802b1b2219746d2404b8bd219bc2e782310d36008a014c025005200ac0138e711a520fa4736404980ee0522023c6b10ced00c62878101218e1da2001c067006100061ea80750d3e234c43086a1119a15bc2fd864910f61494000804700920134025844f11224bc442785e1224a441c56987a70f3e12dc33990370e8e1d1436c80030afe180419781ec80eb218435088cd00ea2244227856f8e6626aa03ac6a1119a15bc45a87c1109e10bc2f4846509d22da484680748f83218433cc6790e662c9a3b4c50f211519e6015802720c5005618880148adf162c1eac56f113a0f5435088c28adf15bc44783d511861da442584ed0cf22324015802720b221d4325850310ba1294231872f206e449a3b4c8bf0a4a00ac012885d0ed21cd4393842303b11da60158027137a118a33cc3d50d3a230a2b7c56f032e0f54461869d0d42232445f889d09fe54343da87b30dbe1bbc2c988af0cf21f1c2ec87c10fd119e645f8029004e20cc267880704fa20622b7c3d511861a7446488bf01e220ca17ac61905e9113e21d946a87ab0f542b7867887ab113c42583d5111e1754012802b004e19d43d387a50f521c9c39986c703b205b4211813b113a20a442e843708c115be227884b07aa223c014802b0622065c1158317100e411414588af223a17ac970444f8ade113c0cb456f8fd215bc3da83b5005601543b487c721c61814464910510651da62b787a7241115be36f8769076a17540158055005215bc45785e90fd21f043e390a1099e181440388c9062e20cc19688008f83009401489248cf30c643e343d58baa009401583ad07aa1c9c3d39124889f175418886790fd225fc4194007800e113a0d1c00703451efe00390f686bb001c1ae47bd800e4fe23ddc00729891236003848c8f37001c87d4797800e44c210ac00704291e3600393c6860b001c182477b800e4b3a3b9c00725f51d0e003928c8e5b001c90c471f800e453238dc007225d1c5600390948e07001c8354701800e40ca1e0c00707811be600390f88dc7001c81646d7800e41fa011c007004501ce00380728da719bc336814c8b2317fc2c846d1847608dc6bb46b584ae08b411581488c0f181c196832714bd1ab633594d88d0b18c4314862f0c4652fa330cee9222e3cd2327c525174906de0628714826b04d40db45df851634122e9c6351145167e0d98a5c8b23192c2cf44098ca610221e5c5cb079515d631780aa825f00dc097438d824e06b21bcc38d06f113461458032869b14741a64445888a1342225c44b29a509d628f82748acf06c48e24555836246aa15dc1b105750ade0d882b6829f00e40a7454382e62bc229ec5b1289914660d8928a897b19849e14409888245aa1e5c5bd22e90f260d89400878b0c344fb4367937a216218ac1b106cd08662dd83c4802b04f410c40138812004c022803f082a148c1df84170c06005443887e5113e1e6c3d8911b062a430c45443158b164cbc44d40158812004c022803f082a148c1df83c909f6005402e84bd0d5a1ec43db911b0d5e430c18a83ed0796220c3338864862b00fc0228409082a004c25e84fb0d5a1edc3578315108e199c42244bd8812004c022803f082a148c1df84170c0621e459f87b1223612f486188c6897b1024022803f082a004c29183bf082e180c43c8b3f0f6e1abc1e484fb002a017418a884d07da0f2e1e5863906e10c5621183148797011401f8415002652dc2914013802641641e5441b82e23772009c41b081221240039059111a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dda151c593166508d61d684230cc107b651a8a3f144229140f68a1283871a740e1800905460a940e1869d195e140409f81a5046a163c5b89239169a12a420442a5995e293c5ba84cf08762e144f7896b22aa1d4419585f904da088c66f86e704ca48e482d42a38d3a32bc1518bd916ea10ec8aa8cdf0b160af2151c69d195e140409f81a519d608d64de873e83871a7465785ed001200bc5dd8b59146a26f44e9832b0b1e2edc21e81a513a606c4267895104da1db42b380ed2a0e1d74333923917010026017869d03861a8411a8339067e002415182a517750a8e2f38669195e1404332816704fa04fc0d282a316ea10ec5c2873f0e9e337c8fa82bc85470a5c16f8f0d05f64d9c84f8e5901e616820b3ccaf15262ab41178a7c8013070c11a833f06720cf4350802f0d3a0b240b38009152629bc35d8a9c82cf1a7401781c30d4208d419e8339067e0b245dd80a5167a183c1d6865280131a7401786a1046a0ce419f82df00122c9459685010b1e2ce491c861e80130b7c13e869d005e070c3508639046a0cf419c833f0592179c2d78ba913ba0eb42eb93f10ece04fc0b38959045643c483881bf011242941e980090e4a1bbc1518161054d16be16f85e70c7219a49f887670b5e1aee1d686618a02194e09f81a50e96133230fc523243516be76989d3034a163c0048f77176e031c30180808b43163c5b842c98bce18e433482c90b2a0b7c1648ed327e21d9c2d08b25165a26bc280813f034a3c340048f7d05f607522d0c4231752163c09f8bcb24722e2c29181010a1619822cac0a508462cf21fcc22b20e10b26537842315390aa64b5816713dd08d678f81c3265e18e435085e7052e00bc34e866909e2546c11a8bbb250a2dd46aa843b05520d0c1a38aad059208ac90f876704960fe4230909f20b5157e72e81631a65118672a81631a550fe67468e85058a39ca164c27d0ae225ac1ad831308c23a3461d8e850e5e0b2435d42a98d3a00bc0e1823517762dd421d82971aaa18e4942951b265e1a8427885e707f20aa455643f98c724cbc2f383d6855309f42b8896b06b60fa418984611d1a30ec73c8d310e5e1ce435d82390de20b2415142358d3a1a841528235045e32ba11ac23503864cbc350802f09e218e42f3869d14fa0aa41ebc22b20e20d661f48570855324e418989bf065609b47ee42a583861a8401786390bce1a74152423583861a8401785e70c721a7411a82a596b22a4c4de80f30ab908d60e1834706864cbc350802f09e21a7465786390bce08bc53e827d05be08d437682a90ae224e41f483131ee60a940af8d8e855308ac90f81bf04960a9c151816102ca359211aca7d0c8e0b7c3c9858f0cbe2dc42548af8845f10ec5ed41ed8a0216520e1c69d03da2dac35081ed0d3a08bc0178bd903862a9416f85ef04560a5c278876501e619fc7458625001508be34e81ed17b2070c552864704fa00bc5d886650bde08ac33486a116d626f421d80f308ba427c397942f17a907b60e185ef04560a5c34e86690b2607b484f8f9283db1a7459e869d005e2eec1d685ef04562dd48ac87351aaa0d620e1c02f0d3a070c5d885931775070e2d7869d045e09f40e18bd905be191c34e8313052e2dac07983d718764cfc66241c38abe08bc332823508761a840e189bd05be191c97341c38b5e08d4117843b0386157c13e8665052e1a746aa831305521bac35d86530ca207b415ed23917bd08d634e83f8845f1a74117843b14f908be117869d14f908be2d7869d0d422a940e18aad052e19a44de858d155208d453785ed0626427c117923903c2127c7d9423586be451c92841678bb2199411185f904da18343be90fd0eaa1dd2017c6a102ce4cbc01782970d3a32bc11a822b0bde1d9433f8625235a002c19f833d21e241c415e92bf0b4203cc0d28e628b432dd453e89bf05be0694004423582ce4cbc34e823519d50fe62c98b74846b1a740b3932f005e1f149978297046a419c9b38e7a846b08d4079831301223a5403a8d9a846b1b5c599416789d61a740b384ed005e19a433e867b16ea08d453e82df0b1e2dc467589bf16c606941158b1108463b4c4ec87670b420ce419f833d1eee0fe400445a190ce1d0a11acb631622108c49c8313137e088c11a416789da13ac017869d0c3e03cc0b38b330c72179c59e89bd14de157613e82df0c8e1e120b3c61f0d3a059c5ec802f09d6059c37980f309da0a5c34e86690c72179c65784230b421d942ae831312d627640d288d91da627bc19587670e62416c3b58743a94a1d0a3b5c33f067a395c72f825f07f236e23b3d0ff03e91cc673a833f1ca9157676983bf0b9e180c82d855d1ce51686110822b0b411bce34e8aac8b4325ac3b589ee82cf187c34e85a10c722a9434e85a10c72279427581b3137a00bc079827d05be0cac32381a50cbe1e4c3c887990e621b1437986af08c60b4c29a8531079a061c0b345a189d606cc4de802f0b421d9a3c2c65f0f261cc43768463247e0a9a2d0c64705be108c32f87990d5e16823b3c69d0ece2a923b5c31304691d9e01780f309d626f42f395070eba06cc21185a08e0305ec169461f89da1a7430f86d78b262cf230fc02f01e613b4275869d0e0217bc30f82910526164c36b475f8e66491a36bced311b20864850858b0c062f7a30fc35f0dae06fc928876b0e6e) (ReplayFast.packedGroup 6 0xb8225fc6a1001212fc346c6db0ba21ffc44b45d18662261225fc5030d420024346808907f209ac25f85f727fe43843da87b30eae1bdc38e853d05c2174238ec0a505c22c3225fc50300121a84997868d01120fe419e90750276479413b834f068e127c5e688030e3a12fc5be84d50a0e546c393c74b20051c764de8f8d1c4e05dc779468d8c72179c3468bcd0e3a4cb44de87b50f66523c30a87332912299c16f8a0c8e3b12fc5428b1b0a0e410430a87b48d1b4ffc87087b50f661bdc34680a50c2a2c32346c53d0c2a17462e88b048c2b1c9c21181d9949207622e8c5070952237453285d1141514f650c8a750ba22d0a281c6a100121fdc18e868d0a0602945e68a1914ea19049968b4302020b7c89a45038bee140c9ff90e10f6a1ecc3ab86f70a7a18545328a0b160a174608085d08c2b1d5c2fb85d708461f44306861504da24b43fe46158eee26ca29ec937161a215c4dd45038bee14f425f8943150a2c6c4e28507208217642118788897f140c59f864b0f821ecc2118721097e29b229ec5f70c72179c320932d137a1ed43d9948f2a0e1b7c3ab87331516522430a90dd037e1c74506897711e2175c29e903e8e3b0b7c14e890100c22622346d2390fee0c7435080090bee1fe417c868d27fe437c3da86e70fca41742fb93ff21be1ed437387e50f6243f43d986f70eae04ec3f3872f09fe1c723f3c5f70eee202447f88ef0fce24d2404c7770bb209b42c7860d08462c2a3f2c93714f626eca368b6c8d1b04ec2fb86390ac62f34401868d0dce1ed486f863f19c60422346c13b179a200c2fb86390ac61a34671863f21be1ecc3a487e50846141c0d292708fff1ffc5e647e58fca2e1c2c78807941e0b7c53547e592522cd4536946d13591a3634687e4900710ec34d468d979a1a343fd87ff937a1ff628388dc8ff72a44a3789ce8fcb2c8c2c78b208e3b1cbc38e84cd09960eb430c8b0d134e29943f28b0a8ff34cbc350905509e11e561b281630f291fde2f386391e3e501c3f886a123a51fd632c849c8fe7075ca8686da8fe31c4c1a487efa7ba15ca3f6d40700d21fae8b984148fd309ac04483f88dfb13fc37e86b08fcf09f43f2c2df03d60b42171c2e305a6045c32f47e3827e1a6a3e8c3ad0bee1f4435847df9bfa3c3c0c18ec08fbb056c0ae8d2686cb44ec1b247d79d5e3c440bb8de88fab1f540c48173030a37223eac39302e205bc6e943a587460e940b781751bbd0e8e3ea83a507451f566f08ea703223c722d3c43b09fe169ca5a47d38b1e065a3bbc7d3136e141c4dd950d0f6e1abc99784ed134e108c3bb858f136248e44dc47d38b2626ea3e8c4230f6a0f3e2eb872714920f3a3e7c4410a16132a3e6c5630bd6173a3e5c0db24bd03d608a80d7053a03d23e3c0e5205d15be21d856e8abb0a9c2f485250d021a8c07984ab0c72157448143a582e20e923e2c06d13951f0e6f28f0b02ee3aaa345cb3f243a1a2a3e0c4a5167e140c83e4799894a2cfc28188988f27392c788815f1aad16be7c78e9902a63d1214ac019052910f621e85ae8f2303fc894816f02ee37ca3c2cfbf053e3fea3a1c68109fa1d0c4a444fd89fa13fc281893a89fb254427e89468b5f16bc48f40d584da03523c1c15902aa39722afc6870abe2e2c2858ba88efb36d47a981591d491dd61da8603082d1db619392c4852b005c14a476b8eb214c23aac27d0c9a52d23a7d05103ad06e60dc81e08d5b1b44356474b82ca058c73247438a1224f239fc5bb0b6a4cda39cc73909fe140c5114739945a14245124735947e28d427e8a2a8abf1434a5e43e19f6e0f8411b823d1b190f861f08d78857b0af494f8d68857b0af40b0855e8e5f29cc5a9892f28da26ca38ed3eb099a285a379c3130de3367474b815f1f111bb611e86eb8ada0a9a36bc74513e51aee035807104f11ab67d882391b2d1a1e28385050a022e0221fc32f066225ba21ec43d087d1996192833114c519864d2832f13050b4632682d08ca7050434d461f9d7205dc6fa45af8662238a2cac33112e110fe487831f11d510f6193832311c10bd682790fd02824f7c26585b105e90f4e325850f0d0d0ebe891837f8a0e075a164cfaf1fe60a7c74642bd86fe3a32153c2bd12be070e153896112ba17dc35089530386252c27f86b10f661ec439990fd12660a8e255843b0e3a4c520e1c2bd12be1a844a98907054e25841978507034a47e43db86af054614cc0e1893e857b241c153820912c10aa614681dc854f0a9c34f8952854f1a744af82a71232430c3cf90811056241a153c2a712960ccc4ae858f1786256a153c3330d3a257c4ae90c30f4a1e7c3d4872120ee1abc28091df127e110432284a922ad0a9622486ac854746bc49941c388465424493402f8626247a004c0090d3a00bc350816680131a8434e81c300122cf4152932f05450a960e1802f09e107b62fe94b8801300bc0e184f103860024017869d265e07b499782a503861a7495592ad0b7a0a2c181813b075a0a9c2ca82a8854f08d41d742a5838600bc34e8bbb164a2ea421f802f0d3a002451a89d30bae108c14586690cfa0a942e285c106060cf419c833f0ace036c0a581a500ee0fe44a8826d0122358a152c28b1da60a942e690ad06060ce49e5856701b6052a152c9d30bf23b4c85089510b1e09b45db860d0f061abc91c8b810a0a)) (q (ReplayFast.packedGroup 6 0x394c72c829b1cb510b63e0842d1d220a7c7d847c1885a0a7414d8e6e8f1306040bf8e248eef25e4a188bd28edf1dbc13682a70b2623da3b7c97b0b2625f2012c0270056009469a436b82f205dc712403d807a0daa05ec0bd1c6a045472c473983fe07ec07547359eea3dcc7aa86ed1ac90e261c48a028e633da47b881931d791cbe2c58593154d15be305856e8e5b3f3c80782a68e3b01541288bf7196e1bb464b471380fa1062388c17902e63ad21c9ca9f0b1e2a82059c0b30725140e2818e048de73d040b78ef08dd70614787456f8ade05bc0ba8f008abf00e42af46e99bd605dc75846b382fe371a1a0cdd906823bc22b7cf4d02f63ad2246c0390add02ee05d848c87270e4c3ea8de1031e3a9a339c6731cbd02fe05f848c8d1b3aac0ba8ede897f05bc0bc817b1e8d113608c84be817f02fc22641b9837207842b486368ce7182c72b464f8c163d922b7c03d00763b522afc03b006e372a266c03909990e7e1cf829d053e3d5a2aec0371bb914f629e8f27031e3aaa29ec18903063b6a266c0371b91046e109832282232efc05240bd823604640888ebe81671f543eb817d02f2371a057c321132902b605780b3015902d62668e04816702e40598d18815b35ac0568e04815f02d405e80af1a3d140e76481911f3113361a08f8a899705dc0bd8e16897f047c0898e36818300fc0608072891b3dac9408e1288fb37e475e81911ee1115e72f8e3d02ee370208ec119023909ce3748272889b02c4702440b82ee3ad21ebc5930b16258a1b5c0371bad0d9e11c86ea823b04740888eca86b3044c0908e3e86470e6c22b42f984ba09846dd42e38e721cd2168c3350691085e191832713150846335866d0a45081e2db85c707e107a66b6815d1e3104e66b88f1d02ba3e22075c2110426081c7e040a3853a0a847d54087842e07d2025c0090bce18e4350932f097e13b49f881390ece012c3b28231010e03ac19e8301027648e40514087801218e432781390d424cbc25f84ed27e208c402587650bce1d9c2b1866f03aa0ed491c85cf0816021c09d80a383d2028c12dd05d0149028e00480a304b507a600487f30f6243f45e6922704b5021e1818635052653d40118359010d028e3f987b70d961ec487e87b30e921bdc9ff82f907aa217c5b68a79143a26e409f9511034a0cbc13e82df099a11140cd844705c6166416883b3014607a435386b285f34ffc3f987b70d5e1ec487e858f0db629ec4dd813f034a07ac26685330c1616c4844425b8012096c5aa858f16a5096e2fb81a5262a1b6c5488bb31462273c0f580f30e6108c62838bcd0a1a2d3a075c1390d4203ac0528bcd0b1e48e45ae40eb801204e43f987b70d5e1ec487e87b50dce4cbc25f804b0eca13b435080eb046218ac32c848505fa0c0c18e833f0276457c1f483f905f2096c913858f0fc90be61fc825b244e24d43798a1c84b71cbc3fd89bd06d614ba118c0eb0c72193c09c932f097e13b49f885e704621cb431a829305f2126c12d810685f312fc99784ed27e218e435085e70742131412dc06d07ae501a118c0eb0c7204e499784bf00961d9427693f10d42179c2b1866f254e052c03b83f90ae250241ef82310c6a0be41b393730936096c1a44367820e04a40938348846319bc17e8637067e11f4378874b1b6635c42968dae81d7012c09c86a101d6140c181823100e201b4226423181d6002431c81390fe61ec487e932f097e13b49f885630ad619bc09d92a70296174c03b863707f210dc0ed84cb07c224bc4a6855d11e503ae025932f097e13b49f886390bce18ac18180eb280e0fe41f292bf082903ae034857122e60f7c20a404b8c72193c09c932f097e13b49f886a10bce158c33785c50b9a08c4115804b0e3e0a4c31b940700d201b48e980a901fa1fc417d80eb091a124c9e94139a65e12fc1b3936709da1a7435085230abe127c32793f10c72179c00487f30f661edc37b86af0a7a15bc09c857107d219cc3f783490342474c29881db07c224b2339d32f097e13b49f885e70c72193c350849f06ce4d9c2b781390ae20f7ca04869d21e6148c2b1866f05f64b043f6436b8c163fc42968f708273445c9978139235a0cf41fc83e922bd04e699784ed0c720a4c0a5807707f20d1c09c836b0e2915be99784bf06ce13b49f886390bce0d0c19c8713280e46b41fc8293146d0d9e99784bf09da1a7435085230abe4fc431c85e700121fcc3d986f70a7a0d9c19c871320ea501a29ecbcd136a29d4196853c86cf1fcc3d890fd0f661ccc3b385f706ce0434085801700ce02a42b883df27510d9e1b386730d1a52242b78a7e8d1b48a45484673893e193433989bd094a1d8c5be43678d1a0d9c5aa920f16911a36539920f14e10d9e24f867309520d9c50a813f05be3cd2339cf051fb20b2c7fe453d814a2f34320853c8063192c018464fa65e12fc27690d100b64fc431c85e7280e15c483a83e9067a0fe230ac43b0c9d140e14985d2897f140c35086390bce002425f868d0e22185438e80090bce18e43508503097e1c44346822b06fe1ecc3a4876f142229b44d6867316461d944ec81a501e61d9c39881eb092e2cd23b7c641170e163c90b88068e3b00242f386390d42140c25f87110d1a1854586858f0edd1c460528bcd0b1e1c4230ac0090c2a1ed41bf4615801217dc3ab86150fd2) (ReplayFast.packedGroup 6 0x23660d8936711b21b0c93a806b276508364a586a3265e19b42d285ef255a18944ac8349235a09dc46d93670d86091c94e909f063e24fc106836292b34ab49b388c5067a20624a5c9590d460d244ad894b10b1256e4ac86a306920efc33685a50bde188c4a584df07fe173c12386c292b30efc351833512b250544a949598b4a17bc31190a1067a0ffc12449538d86252e950936707561d1a2dcc5b92001209681e882512960c9c4b7494b904a27ca40ccfef0d1b2064305868c8e5f033494e46b3865e0ca43974665863e1acc2c98665131d23267f7894b047623246b7494b9b6208ec7f68f6c87eb17b41b883f4927b22dc645893d06422b642528aca9293364c6a482cb1afd02be0578660927f10fc3a289fc927b29f42528a888237048c08d4933822a3b2a493c927095612944e24927937612a44d849258d764ae2460c8c102c63e6a48cc83300ea2072483c32b0cc923b618c88ec91df036c36148dba036405c2968f8e849319b426f852b0b860924957447588ea268a46cd367274a1b0a46ac5f720f1234e66f8b4d095212945ba44e5877e1392467c1771c59232e8068f870a524042462d00d1f0e14b4804452b91962314294852b2049232e7cd8f9f0a4e3e5a464c52d1b59231e1148022918b40a4296902a849309243f448c381b653fa158c1cf056123066d893a51e9d22fe705818f1d9d1d0e5e28ae701e22a5217cc2f90e8609741308d1a8e871d0c68e42f985f2056445f825d04c2378a45fcde904be3c8a17cc2f91cea097c6df48bb9e0e51e47a948b98312063c75b48b7916e05e40bb8e28916f3bd40be8ddc916b3c040bc90189167395412e8e5c91630e5402a48af8c8247e416f91e8915700fc0228414915338cc0b88f528f431e8429848a3a3f229ca3d0c7a123d922864f38758913f0064a76489d8baa43ba447d3e7111e3c1c0bb8e329127062c6ff46b386420cb4330453d8a7a224a30fc0a503662c1a1d2c3a51c063b1c0c18f14874b0e946f681771d650e960b8816f1bad0e8e1d283a30c3e05ec359489b81be13ca42fc26d123d1c46070925e8de71c4437947d7a7a250ea2bad1d510bd0e9609d83a486b303243eb411982320d62225c6290ae90ef61de844a913317e48664433865210ca1aec1b106b9224e7088dcd030a3792178c32905e1224619883290cc1223e0bd817f1bb91eb63d68f9e8e9f05d40bf8df28ba70a3c2e942f18e9e0bc2446c0a50b3e32ba440c5c717fd1d0e12f8d7c89fb0ed49d6444d8e8613f44ac431f8c0e1134580831f1559113630389ee84171134105487d81e22a3243bd0a51142103a42ec85d1e9521d63058dac90df3dc43058f9890d33c2c3058f168c9f193c7bb4867a0223d4c0ab8f9e9067219c4198e6302ae393a419c86702c220ca433ce951f0e054c79e48659d06182c75048639fca182c805483d907a182c41d485f836a07f4146803290bb182c79644b78eea12da10dc21b056521669eb86c290af439430642b38566078a42acdc31a4205646f94839a0ea469418044b7876a4acc25b83f6905320a442a817502f63ada414cf1b1d9a061c7cf481b9a9e34fc0c38d708fff031c8b9420b84162cc23ebd35b1df51f0e3e18d8a8e2b1c5498f44cb95da0c2451e41c387ae070a23ec47d099650cc76f45158a2a4f9c0bd881a8f873f8c7d386ed1fd50a8615087d688a717ac3ff435786ae114a148c29100451a360b08e9e85430a8473b829b1ccd0eee0ac815b1b350aa615483bb042902fe2f88256817702ec05f440b8d1a1f0c0b8840a8f8737bc0b78dd880cb019475a8def031e3d02032c7c300ca37623e1c18903063bc2261c05d00b2130a374ce010dd205c40b78dd48f231f0c3c8817102de37323c8cdf903063af2346cec91c0a060c78b437d90520df220dc68d0f22106c8944065830a3892031c06500c620e47f348559ea605bc78348539c42055c6f94713a7de43440a583c10e2521467cb8e9f02be36b2426cecd031e3822425cf8b1d92061478b483b9fc620ec7b748219096208469681631cf1212e7b38d6302ca395a424c3b50bda0fca422d3f721e520860af81611b051cf6145873c903b20744108d9b02aa3cf2410c15710411e5641387950ce5210e7f28f6702f63b62420c5b70b8e0fb241fc5b70b8e0fd2159c2b705530aa4159483d9f2e40240b18dac9077058c6c5483984c63f1241ac4d509e920ce0ad8f1a905f085415b42a18fae0a8414e8fa089831a7c24f403d807200f2246c06b00ce1302075c0eb091a1ada346c7911d6d15be2b7868d02f605bc7974829a28a393c0aa8d388fbb397c3cac1651ad50d963ca83650fba526c721482782c2058c69b482586120c5c530472f8e5e296a410c1631ab920767c38d6f02ba3c6a40dcd4b02be390240ccf6f0c163e5a40bc14d016501960328062902709741308df6901b39f40ad8f289013025404b93ac900f047c85747ff8032077a3fecd6b02ba3c5a3fcc247049a173a3fbc5b70b92095a3f8d3ad01351fbe74881531e711fb67b3860b1f051fa62dd91d68b6b16d4a7b46c38fd21b0c73147e9a882058c0b08d388d871b0c6b7444d8b26163c59740bd889a02f23f3c1a502211f5e7d18fdb053e39e23eac42314210b3e7708ff3059e3f22127c24f27290a5614a86368fa3163c2c98a408f835254306439f873e))) (q (q (ReplayFast.packedGroup 6 0x34fc0ae8ea694e3023ca14480b90164002537c0fd01f6019c9c24a6b9d163dec0b08ff694d30d14361407b819a01ea52ec33f10391926320864d0c91209652e88251ac929760ab81631aa528f651e8161286920960ae8f0c8e8b18d424e46438c862aa208cc31f104a0b7c3a241178232045a528d26f06c925662e389588e2b1c541a44877a6ce41a2236ce951fee35ec23643f787ee507c43b930e94931874311849a93cf366c4f38f3c947f3fdc745815b1e6528b632086498c922a9a27ec39d09f9246699785a503be2462511c5ef0bda4e92242c48522712466957927487fb0ff424c491580ee2f2404c411d8fda193c14e8672822f047448c81171c690e6e48a8349076e20e21ccc39907360e548104001809a00024fdca2d1e151fbe51187ee923b19747ca48f9836a440a476c8f9123a23b208fc121023d209e7c28a3f1e75057e0af8ec088ab287c5278a05146211544fd402f8626209c184906d005d1b5e21e830d06261b5a431c86310ca05844374a479efe3cdc0a98e8c8fdf1fbc7c1491586920edc48a93b2948b34343e89034916f22dc356843c94830d1499f8364944b4a744f293a4904f0c2418988fc8fbb25d441387dc922b28948d6415f9c72057c6a2402f86260c2401789111236185448a4a3f82aa366251ece4702ae396214fc2a112b639a43b8829e8147028c735829b1d0d28ee1ce849c946f3ce474881591b2d1dc63b882391cd125d674889751f0528b60ad8e568ffb28b43fe815702c63562516cd971e7205547c14a2585564fca50ec8db1439288e511815702c23932511cf1702b6397a4bac15f1b2d18ee7988e8502a63dca2b6cdbd02a6379a082c0fd01f649bc082429f853e0a9c2b68e8e88db11b431d8974943b3a4c14f8fb2942b3cfc74b81591b39023e065808f07b9279e0ac8e948f832164048892c8baf175c21187c10a651dae4f3876a8ebf49a4252875e85eb0bd43d84a1396a6022c5474a0795161eca06acaff12d227b455580d517b921f643e8adc91db0c44476402f8b1200ba151c4ff05452516510808b13f911d623a8317062225c2478c8f1128923e648e88f9140d24761898309062e24724b6c96d06320c5c47d4a0f82a6370a501d41b02ae058c6a849cd939a163c4e74a01837e4e624fbcb9b05be2a1a4fac5e9011252824d8c64b136110ae3d287a90e661b1c926816d06b62cda05cc0b9085527ce2c78b9891e30c5c18c88f092db2944189896c91e70c6418b88f2928b28a4189894493cb09dc37249d994fe2d040458b7c8487176413682230485272e57e8bba93732d540788a72936319043268a8493572e6c56b8b4a91f30c2418688f8930b19043258ad490fb21f45d649838c8252ca4bfc7b112fb446c8614979862227fa4bbc46908ce3be22f0c5e128b912f618b8675097a1e7c2d6945689c3014c2704963999e32423c9d397190509ce10782728f071e4c3c18d6902a634ca4b0c4ed27f91d2e6d78ea102be3e62378c6f10e9635c40b08d3a883b3fe477b82cb1fa9098e13082631f8d08162df82050839257e3d48089233d257679b8e8d02b236524adcd8f1d0a056479849598cda16ec2e183b92851213678781871d810d461a8884d1f21255e23484671d8d254e4338f1103263a9a4a5cd3f030e353a49ecdfd03163c3a48cc119023a3982103c05506b6081a48bc21d03b5236e1cf852d0859216642c88da8ee334c43b88d7290972b242548abe8de71bcc42548db960a12ac58d48b9917238a477a81831e8922e645c8df3030a3772417c82f09561294513482f942a12a450f405f8ace017c41748cb919623040c28dde91b3401c7a4815b1d391cd639a8f8d0e6a3c640c48e069197062446048c9807200dc6ed48c582fa062478d4351909a0d42460ce2b1e8e060c77b48b79f723ffc6cf86ed20250cde45b8173066d22de7a3817d1be9213642684bf1d7206047574867830e0634761485989521294586484d82e605bc77b481982e205bc6e847358e6a3d0c0b88e268e6b05cc0be8df08d77009431085b70cfe1a8a106c20d20211a367158ef702ee3e42343c79b056d009601286a3014a06cc99788868493092418b831911e9199633283190622245a332c957061a2bb22f1c8b7109a528a265c4cb06220c5c5004581956a2cb40788a6887df0fbc25b43ed868600ca124c957062628f2012c02504920fb4343886687db092429586a312a6092446580250f961a1c106411f822e047a127c24f019a0fb49ed44e5a65e4ab4016411f82463afa089c11f02263b9a1f6d1a507cd0d4678e81851d9d09262918025804a092435190671231092601286a30b4a188c2724025804a1a8c12483ed0a560ce426e8581028e05149df8f1f091e008c1a886c28b030fb41a1852b09ba23021f6d415286e1b0a124c6a3004a16942f78623286e0d0c12486c3257e0fb4266c81911890fb61fd857b0b4a189400583390c3a4cbc1ff85810fce3e3c332893c86a34afc9d285ed0bc60fb42e28350841b3e7c0b08ea4804b1a8c4a5820d0d1a0d2401293bf10b21f1484e40258d46252c106868d004a0d2210dc5ed2915009635d87c5248a4f5c46d932f28964f541b892a1015a086c01288b719160e7c266811b0e692306a2588c111b252da346c33d1fde231446083ab26ce1a32460c8c502764e94464892d1181) (ReplayFast.packedGroup 6 0x23c44b9875f134d07a67fb8fe31d2a366c7108fb51af608e413088de83ab09248e990d7034213ec20f879707f614cc24e851f0eb623c487e934b139905ce8d682510fd2436c95241358d460cfc86b91df21d503be74f81651b5903369b386c281634f542f14099826a05cc3758ec0805f0f94066402d805a00bc04c87c501f902660168277005e07a404c833d210603ec00b845481334d9c017c02d068e00bc28f802f005a0264058883301de1794a1040ef805e00b404c80b10cda092c123824d067a0d0c351906701a6033441986a30cf6026495f851b0422127c2b98111053620bc39a40b1805a00bc04c80cb2896137426a84db00924f5c94e801101c2092c1a180b10a3a1a4c14a80dd97ca03ba058c66d0d46034c99785a50ff218741ff88091966120c35d409986ca1354361402d805a02c406e933f016200b4017866d03aa0edc127840f013e02648d2801722de20cc83388ed0f260f7434984531119093e017851f005a093c1db81d5016200bc33688330d46419c33e867b01a6026ca14801b00324f34a059334849f01bc03882ea843715b46fe40cd819a0ffca1441d5805a0ce4058804901c200bc26a92bf0bc502c6016933f016105ce0bc81731d5904d67bf8eeb02de3cda058c34514d2454c1b240799606122c23a402d805e147c01640658d2e0d22016c02f05a2474c86b80b10d46419c01680c900f100b6168802f053e02c4351833f21ae419c9e4811923a619b40ea821b0cfa00b403282b3026a23642168a37101a1b4432e88f6826b075409a865d0a360a8405241358c1604d2032d0dd22be076c010836c805b435c9e491d301a600b42da915f29220db400f91bd00c9086e83391d3265e13948e982b321ae4f2408c851b111a0a8409a860b11b102c616890d723a600bca2584d5113e086c9da93330162246435140b1805e19b410d82d1276a474c02480110e2e4afc11980c919e60e3444f84d509ba0a7c99e83ff049e0cfc0fa846d0162018c49f83090cc1086e01782d1053e0fd424890d70232474c44f81db09aa1a8c10d944b0a361a8c997836f0f86223443a87c1201a0594751449189aa12421fac02f09aa1374a2582d121ae4f24351932f07e912468e984e50d450a86496882f06261dc4150448b864e2b1c18b859485370e7c31d8a1d11b6055c14d8f20890732cc51d411fa55227ec0ab81611c89044e08f811312663de222ac0a90165114e0d287de853f4dc416842118aca19b41df926083f7036c02441e9819e4d7a0acc82703d2058c0ab8d5a826b39fc79581591b1103760649296805f0534017852304221a7434980dd23a60d1c0fd9371026a030c14f840d948609440548453010104d606e81fb005e148c34e8697068e4dc409a429f91da13cc4f34135826a0534279859d10aa279c74082610996249c0c48f4e83f703740a6802f01920e3495f85230d2e22e401785230d3a13ca06ec02f0a461a740a680dd09e6207206ec0dd005e148c349869d042205340fd92bf053d07ee41981fb14790a7e01785230d2e103214ac24d01960844a1483b50ff107ee279896281bb00bc2918697029a0d2452092bf005e148c34b8349260200bc2918697102d00be06e802f02332f24679402f8a4203741a2833f068e435c8e98119090600bc093838d092612443cb80c318de0a5491c90830cd2041c0fd801f003a039433d8c6d09ca0db423686d70b390a566378669109219ec59541d5951e256a017c0dd068e0cfc1a281190906474c0ea8295018606b40969239029a13c444684e5265e279c2ce802f14890a5606e811921ae0d1c19f834503aa4f2422a41d58906474c0a6937103aa10041ff85ed076a19a49a985cf052a06ec8814295911a17b40a688b90cf60f7c2b8802d05660a54017829e83ab081c2f6866900ca030c0ea807f0151120e86b91d30192120c03cd265013617bc00d801900f2094c636940b03bd120e064838d0bda0ed4241867f265e1874311849d07f65402241d2bf195603241c68455829a0196032860b0a790a5644687d108a9046606e8345067e0a540a6937109e628fc4f381190b390e1e1c387f4852b037419f80c9071a053427992bf117103760a6829506ca4cfc06e440d829a11fa06eca97052a053440e8a510cfa0d9406e90830cd22a7c24180c5081a104404086270939120e54f833d052a05341b2847fa10602ca1e5c4ef0e590a5654b8669029a4afc14a8339267e20cc33d8cab0166124463781c4852b2ad454b814d106632ac1e588330cf64afc33489c106924c7c059848b09261244637829487972a5c0a68ab5106613c41f4867b19564afc33480d3012a025c569847f0906478423d83cb22be4a94059833d20912b4e54b869d029a2ad441984f101a60fa4655867d0c764afc33483350692023c1258603294e044439a865d11b6115255aca970d3a420c95f814d066a02ca54fca97153b1a741684a9b867a02ca54bc5210d4528f604784f48cbf379c0bb8eac88c3190493c865e838311840b28d608163018c7f38fd31f763bd4714901b01620702321c6470c8518ee51e863a951708ac8d242cf95160b3c77582cb1f992a4e4a6826d139d217e42f89a481bb188c31786290c620372538c0cb14e12a3e547815d02ca391a547cd2f02b6354a545c2cf058e0b147684a819502058c0ab8d3c9503)) (q (ReplayFast.packedGroup 6 0x47c9c1839d003e30e49988c55052e16ac1038306823f01541ad85c90c66158c12a8339052a0bf41ce93310e3a093c45b852d023d019603282f9068a0f5c2db805506b61724319856904ae474c909825287af019417c93a104950f2e2b1856507ae0a9a129c033003d019617c8065093e13cc28e86a280cb0be4032824b05f217242db825504a60a541ee8cc90b9216dc129856300aa0d6c9bf83ca87bb092c17c839d07370be4998839a852b17242db825300aa0d6c2b18294873b31a437d41cb8396321a1cdc20710690a7e199915280cb0194351424b84960be41ce424b85f218cc1cd824b01a60be4319829f0576007a1cec633068a0e6e15b801e84970be49bf824a85f3153417c438da542139a1b7c5630aca286a17cc55105f10d9e6d483ec85f30be429c836705f70bec0f9436785f204d219dc20700aa0d6c2b18565060f337410542f98a7216fc17c92bf261d0bee62a888085f3429444042eb85d6339a171c2e3089a0c1c99442eb80aa158c60686ed19450b4611b823b17e50a5663d8fcf20720a9a12cc25900aa158c14a42cf80aa158c5fd836719350ace670852919cd0a860288c7f016e2fc214fc05506b616dc2b4821d242504860908b6519190a6e8e981dc852b31ec64186ed17e1093e1278c8c84c330fc6484123998e034c664412182460484640403b807600e4627424f980e058c670424b8f264e5c66541f389de42ca0f4c05d00ae10d20eaca230cfd070e0b18948823f02942c98742822f038402440fd81b20d92077c01100b203e2075cdb902ca346204bc14d253642b2049c57d10f1018e4de884a805f17142e585bd118500b626984f2803f00b4031801f0ad2158c31985c906060bf49b0802f03c20ce406e402f803e1724319802d05fa034c34b86a2803f018c0178a6f005a018c00f8029005e024c07780eb1992025a07ac60b023d03be065833d107103ae419833f03e500be016801f005241d4115830300960cf401790f101fa01b4952402f805a007c01483d120ea0cfc2f780630cde0cf40178097823e182c3f74029803e018c01686a3066641d441c802925ed024e064833f107100a6035805700ce024c06483b70e29009619980b2803f018c03b802d0cde007c8e980c926664ed454580250096025c26a815107ba4fbc14980290b81025e2d2833f27c100a60ef833b209100960168063003e4ed499985f101922a2c66c805900ee1a8c19991ad01ce1c0c34990a6803f018c09d802d0cde4afc04484fb03aa012c34e8009012e4e949eb93b3282a24542f680bb00d24d9c0f1801f09aa054433d83e90052148c14980e109120e6491c8117007a0e6c1db87f30e721ae418e87b10f6e1bfc36086c50d5e1b2c12581c3004a0c4c0d286730c9e066429880f5137a0ba2012c1a502d5007e0ea802d00c6025c9d2804b2766019c02b806b0bda2454a0a869d0cfe009430e8623225a0dc41ce801f0ef1025e0ea802d0d3a012c33880630cde4afc1768233045617bc04b93cf09aa054433d90f327de1f2c291829301c211ec2449239235a002c0fe833d04a602ec0ef807106e20e6412581a5017a047433987ed0636009c075870e812f0754016869d0096018c03b85a50c4a46b419e824b012e038488b851b0295025e2f7802d0456094c76285a50c46187403180770cde07a4127809701de009427e849c81df01dc8f08c6d0042007465980ef0fe1093e9b3929d17921332125c0a50366221a0f4c72f07fe0f9a0eac063005a1a8c199869303aa4f5c37293b283ab46b451280e701de438a067c60b0169018e067863300c600b42e48302837306e416382c51a823aa40aa8eba837306841658d7d1ebe0554791417394063c92067c0cf00c600b40b9812d01ee0a4c19f82fe82e7033c8418063005a05cc05981b7069d05ce03180cf103a49bc0ac802d0cde13ec19986a3067a0ce4004867d03721fcc3db86af02e60754208808100ce03f20eac0632106182c3c841738cba41ec05240cf80c600b433781e923a64aec8e781f504961a74199907505fe0c040ed80cf0d26189414985bd237a524429e817303aa514c2b98777062e1dba125c1e923a6018c01692bb03ea473c337833f20ea0bfc18081db0c560a4c2de85c5237a5244067853d02e61a8c0ea804b0b06070c189876e819f033c13c42478b6a09443f490db03bd07a6031836483ab0b3c4b7877111c106e6412858683433b0c6a381551d5d05ce17c853c826b4e449c040ef810a13740a540cda6723242031c063005a33a401680630c42189c2b186310cde290c0dc856500aa0d6c83087e70e59018e03184d5005a03bc34e80cd21ae012c291923921e60dc400481a109f619f43f987b70d5e04d4a50841f0a66044209ac4d509e1033603184d5005a13ec06680ef0d3a148c004804b247217dc9b382bd0db6044450d87e7262903be9bf8062819b0cf403184d5005a0ccc35182fb0cde4d9c27888210bda0ed42e783ff0c161f72031c0cd068e4c4c8e9802d00c60fe402581e300120d143a6833f0b3a1b6c21f81e90626164c1534063a626474c016833f1e3e1d34351869302e6076c3478345026a16740f4824903ea018c123917d03aa03bc21184170a4212dc3ec85cd07820a4c17e41d58276075428f85212491091e031824921ae068427d83fb01de108c290840507de) (q (ReplayFast.packedGroup 6 0x112407a93a5253a09540339093093629243eb8659264e0c5c6864103a14a040c3eb813788fa182c09b40cf8be6033a126ca4b01e62dc2067d0a5022e11f4067860b0f1222d210dc17f043504d61298974823f14e427b811f089204d412640f58cda139c2dd85c301e90936340833503f2096415e824d274909663408890849b429408b85f30936292423e8659264e182c06786b30f12406209ac11f09ee04d43df41f7906e0b9a09ac13b043a13dc09a93a503ee0964102c33d1042182c3ca897483ef07dc861832f066210fc2e887a911c2261c18b80f30122511a09ac4f7028a0874224824d026a0954102825995720af2102c33d040a48e43bb4255a53a019c849849b149219649938776826b07dc18e843f0ba2060451283171f01047e3408259066a047c44885f70269047e4d58ac70a1e095408f425989ee1efc10e811d84ae26c40f0824d063a0ce419e850f21c22a1c51489f70f6609f408e86f70e01095e4d890c304121e7c81b86010972262210ec28b0a8e0adc10e8339001642b478f85bd2425095615e90a5022e04aa09ac5d5026903d601d83650fde29c407a42538c162082127c19303023b22126c6f10be6218a125c84d02ea05ec756420b8bee04d20aacf3f28fe05546ce40fb81f64d9c228851080e70d440398953097e3aba0d0c35112a612fc0c081a0840f06047c042058bd61ad20ffc181032a03aa0fcc365214a04aa0fbd0c304122bd43cf9037265a125c553411182220d920f9c567066903ae0758dfc83c3445c51286f1057a064c0c08ec1039738d40b28d3e826f115c0b08502823f1a3495f811e826b430c219879f130a1772098c18112a504ae0958131031a06040ca8de0826304ac19b8f1d0312382a095c12b0262224c788413182ea05fc6f4412b866e3e42091d1fb0e7904865f1943f16ed047e3938da282330934a104111a14a0e8c081c10b28ce043206ec42f07ed035e09d88ca81a7149446940cd89562372049c0e3079101ce0ba886680cb0a1417b40558a0a476a028c6410c85013e15482b6800f0a2c003403b8076019408c8050807700ec687805100aa00ac069937101b20a5c0278c5f0072046c1a28cd280cb00ec02a835b0b6e01cc96e803b00ca302c049803b00a24bd463c815d19c9024e01d8d0f00a20154625845901ba0f342ac8d0880e7155c0284065807601441ac9333189631e40ad803b19c90146028805900ba0194262809280a300ec64880510206019402a835b093e2f248f0846501ae01cc1d388410199035e02a803b072a00ac2b28569021e04c409b812b1896334c62f80d70426121c16581f8819b019401d8bc9192203341008110820701541ad803b020620fc6488d0f06de11646259331022300ec61f4103823e00ec03285650ac604449a88c911a1e14a468a83fb00aa189c318836f094a11644de835f1896533c5c74093871601140218041007615946588d01183e024a032c0650aa6040a08fc5650ac6082a081c03b00ca324429f8d1526aa07dc0bd8c5e81bb158c2b29368819b00ec4b1929d019901960698065007618c482b40d3807601546878c4b08b20dba032c03b19ca324413081630f96302a01dc2f900ca00ec02c80570359019601d82f900ca011402086270c62158c2b288a7098633f443f88730b1a21e2032c03b001e01942a5803b03e601c626a90d080cb00ec01f8102807700ec1a3803b00ca01c40698da9024233241758da904b20cf40c080550ac62ff464e86ed19ad01c601d806505f2048a01dc0dd05f2047c09690bf0076034c08f85b705f201541ad856900e2474c90940718c66172408f803b05f2019406980dd025a21b419f82fd0d3a3b4c1a280710c4e0bac19d8033020a0b8a08fc03b01a60484664811f01ba019417c805506b616dc2b486fb026a484c03692a103e504d602a835b0ac61cb438e824b0565048608f806505f24ddc37d411f81ba019417c86270c62127c9c683a101b21282038c0dd00ca171c318838c8077037417c803b025a42fc06e803b023e019417c85c70c6218cc2b18569040e13d427391d30e9a1fdc0ee8345006500ee08f82a101ba019417c805500560d6c31385c70c621724319862d0ac616dc2b285690c42095c09a825524260784854807103fe0a5c9c6812101b2126c01d9151049e22c462b86a90e320bec102837918aa072a127c055005633541918d12826b047c2e485b704ae037403282f90c4e16fc3198563052a1c7417582cf05a20a9c127869906660ce4332803324de04d2127c2f90d4504d602a85292085047e17c80dd0c66188431880650c4e4cc416e84f281bb047c09a80d30c66158c2b48345056e078406e4135823e019417c86270b7e33fc35141238c4e16fc8e086a2823f04d4032937b05f2048a032c065068e094c032811f05f2172431985630ad2007c14d803324ee07cc12782fd22a5093e14f824e85370d0c032425380ca0be4319801f04a6034c1b3425385f2007c08f80650c66158c2b4839b03e649dc1f6411f80ca0be431985630ad2007c09a92770575019617c801f00ca034c17c811f068a18cc2b18569053600ca125c2d10795047e03282f90496047c0698cc90d3a07cc127c3fb1976189c31884d5299e148a08fc2f904960194069811f271a04c4100806b0d9e07ca08fc0d300aa0d6c2b185650d3a) (ReplayFast.packedGroup 6 0x436045890e80770af408686f0800315340004029807600a203dc03b00f5094e01d9490805f00ec017424d80761212047c03b011d087601d8a70842700ec15841ff807653fa0fbc03b0f8d078601d82a4838b00ec0e2416d8076112a055c03b015505ae01d93c482bf00ec880414f80764f2a090c03b0aa9046e01d92a681cb00ec072410f80764b0a084c03b2581020601d8080817300ec2e7408d807618da000c69f000100f64ec8acc8003000401e80b9011a13a40e48bb50b1e2ee201ec03d0172023400081c90bee19243b18b730b1e2dba05cc00109d2023401e811d21861e7c81b81c902121804028c2091315013609f9510807b00f40468be30b1e48e45f0403d80020234274803d177607242c78bb6807b000404690c3027e02e40e4803d0f3e41dca0785b108764204028804d021e163c52582db032d043e58082db149d01463d486c70f4a1ccc4b680510b1e292c126924d0b2605b41ad89f517a901463d486c70f4a1ccc5ef8a4f1aaa162c926816d17b20d6c4fa404d80761e7c83b940f0b4610ec880804d0b1e014452584bd155101365278d55062e10aa01ec1c921861e9c37386df09d2043c274814d0a720cd4095804d257e036401e410f8362046c0878319024227ac2c980610b1e06fc9cc8bd4824327bc5568cef17bd046e01d828b2202002c8d391fb0ace0cf43e585b4821f25ac2c7896681732dd40e485a0811b000429c852509d2452404680b9021e2d5c5bf8bb90872129c325850f2a1a164c688815f0f65043e09f85f7021e23543208763169502e608e814f0412143c53f408da29204840468b5917022eec86187a50e664804a74859306b628d490a8bb0811b04fc86187a50f3e1ccc83b87cf173a2d3421d808d08b611741ad80f31456164c90a8b92811b430c3cf9077027e1f3c5ce808d0c8e2a22046c13f21861e7c83b87cf173a2d34256940f07660ec42d685a908762214444811b0f521b1c3d387570dbe1e941e3878b011a053456c8311199a0a2414381810d4e3c5c0b587290171023601d8b9d169a12b4257888511120f1c4e4808d128e440430189f2811b175418c826d0486166c306808d0e550686136826682bf2ebc39982990bd252240d88a32829f430c3cf90372a1a12e45be412182422ef45cf8409155d047609f814e823704fc91387cf1699000634f800082230c4418c891a8037006c01083c30dc504360c9815e819f078415e403d866a00f43c180af920e02ba01ec33504b21e0a000c539007a000427b81a124fe105428890a508a2465403780ad81f20d9201ec001019e14e493f84f70f7e051401e80ad0932094c08340ad89ee1efc26c84d724fe043410e84f7023a1efa01ec4f7028e49fc06c80fb286e4a8414b806701524a7408f8dcf015a00f408d865d119904365f1858f0826180c5f04037806e07fa067c001021a14e406784f70342415408841a1a4fe512c1b6806b0fd5033e06c84f724fe084c1d180fb09320d4c852879b03420c7419c8159019e459c18c8311150217540fb891b122611a491e4213a8964a84037836c821b000427b85390f7e084c93f810d04ae1264849825380ce1faa086c14509b2135c93f810d09322594240909300de01b4033812906ea0db494e8021040a46b42b394070b7a0bf2086d27f06b6087486187a50dde1ccc0868253169a2e7454492591455094e129906324023552129ca7d16ea288420987eb0202163c16f8603076e093471b421d807649fc14585550cb60aec15b81b5067247fc2c24213a4fe036407d943725420a5c037806722e60dd494e87d7015a047c01e8dcf099e0c6432e87c90235082e197930c840f04fc09e8ae283ef07dc09041ff973e142c5de41f995fe0c344b441f786323f820e5c32f1315070e08091171d9d05562fb877f0ced053e286889c821f2e6c46a8be28207036c92e40cf8496055201bc50d1029000601b80cf0a72036427b8103089221dc1a6849b052e196402692a1286e019c94e91730002373c056811f0cba235c08d4103806e033c29c80d902061a7c02681212542047c0339172820700dc067853901b20e6434f804d25424d9ca1b8067021e0a5c94e91731b9e02b408f82130cba235c081411f829e50f40bf817b1bb500de067853901b20e6427b8037089221dc24d8a49052e196402692a1286e019c087929d22e600046e780ad0426047c3bb8577211e1f5c2af811b05ca053c0e1943c823f084c08f865d04122324172411f841207da01bc0cf0a7203641cc84f7006e013409d92a126ce50dc033810f052e06c494e91731b9e02b4109811f0b2619740a7850f17222f1c2b8414fa37e3e7208fcb9b11a223341738807277101361d192bf03420cf42b7886910de1fb40ae894a806f03642ea80370f7e0e8c95f81a1063a082a01bc0d907324a849b3943700ce043c14b929d22e6373c0568213009a00e401b814f119237646ea8d170a1e19741e68b1a809b040c026820905c9040e17486ff0d72218443d8679109d03d636d93e4819f047c27b85390d3e03d410e903b020607e406782bd039603840a4807d03c307fc37841cb8de206040c981cb1f01040e19c8205056e1a1c147804881eb13dc07a81f909ae13640818a25057a078481d8b03040e1bc20f0c1f9028e3c7ca69878c820707840fc40f589ee0cf410290a50206))))) (q (q (q (ReplayFast.packedGroup 6 0x1640d6801121a2135407c86c28137016402b82a5035a0044007814901de026c05640ef8022003c0a4805900ae0a940d6803f008203bc059404380b2015c15281ad007e01040c1804302ae2062077c2110d2e0a9402c805d0d46007c19c84730a4603bc2628353056d01ee1ff807a854b084429c82a50022003c01f804105de052c20d42ef8a260842152c54504230a9410888ab00b2015c01f8041035a0e8c0778375279e1bc2152c2111156011402b800f054a026c07785590de108464558045007e0104008800f05de084413a814b0ab20e8a108c00f00ae011417782a501361cfc455803f27a601041b7849906f2222c286886b042221e43f080ef0662156428a84eb15ea220a1bcc04505de22ac1b7804106f2153c4bb902308de3c0a1bcc36f008a00fc020811f12ae119c234817f1bad0bbe022804106de126417783790a1e1414456437990e2141c4454375808200fc447436f80ae0114007836f054a016402e84c486df015c022803f00ba2ca4575436d831e3ae21b5c17b1bfd010e021803f0082060c75481771bc5060e021803f0082060a1b3c5f710ad0d66450852e83073aec6fb81831e110d4e02280410c561d121a8d1030a450d06022803f00820e920f6c65103d90a46073829102910c3e0d88215011908a62f8822901710bbe01f804511562a640f442b1844a0c3c02382ee844317a42b8414f8a0211c20a1c53b056104c60988a310286143409f91130f6243f49138a1e8287293c0a187530f521a741104143826228c40a18a050666477c513813f0f9d050e0a78a4d0286110a0dec4ff0ea21ed423584c88287053c526880f026228c40a183291006287a0a7c311026228c40a78143026228c405286710cee1a8c3cf907721024d2c2f08a27063a477a0a7c13114621a7c36e8a4e8263287c09880a5034a053c1a087590cce14cc51381bd149a108ca848a10837b06f409886710d4506f60a783410f3e06f4110d0c3149906f609880a5143e053c1a087590cce289c0d2853315b61f520a7c131014a19b40de88110a0e14145278a27077e4164302905523be195c0a780b90e360c741108a050292275408d867b14990d063648761149e12ec098867106820d364be875a868302940d2801f143e199c2988a270946112432b80df093604ec07f8199063a532a098c6a1149a430c3cf910d0ec2143c85d88110a0e02940989056867706340c38eea816b02d41b58340866f04f41848f3e86470cfc787425984b202ba183c0c326bd0bee777816f1f1105c61d180d902e10a3e78e8f3f02c2058c7288d5f01b24afc1d140e5a37a498c32b80e4820f049c06c8107051e0ada17cc0e12379040e26a810285ef233c77e42eb844609b444c41bb8c06440c05c90ff03750b9e0a086530bf6184430c875327be16c42d4870c83cb07940f5910317b90b4628582d085c714340cc421d82ee06447b1411985c60292047c21d011e0462171c1b302a9096e1d392a282ab05545b1869d00532d840aa8b6305ce00a4561421f899e012a0aac9b5066205545a7813f0b222d0c91c825a82ab26d419882e71586087c0aa8b6105c61ec488d91ed143219d48d482ea82ab05542f684ed2556090600f88e482ab05542878b43092e096a0aacb07136a0cc410f922d0f6a1ec436f911b02aa2d8417b80a51262088c048826d0482164c0df90dd16b5055658382e7158622f40aa91a914320bae18c82eb16b50bde1738ac3045617bc052821120b90bae267893085cf0bb444682e7044e26d2173c69d16c229d410f85b285c7442c5ae849707a62d0a014c029014a06cc3028b4305ce2d3c28591190c3e057c49882e320b90b9e05283330a3e06cc1734029814a06cc199885b0cae177c34e8b610ce202940d9802905cf07bc82e42e3866607bc05281b314ea19c45a1810109e6007c18c80931dd9099e1688b1d0d42099a168c2d1163e0b7e34f826685bb1904a5742d18412299a15ec0010ab5099e58a81a505b62c741338b130a022c6c9848b0484cf2c5416d8b1d05a2283418b82dd1246099c3cf903721020b7c55982bd163e47e453342bd85b60ccc58d802903de0af216fc27f044a301216eca0d05ba2c7c16f8ab3141a0b6c58e91ed0f3e42044158a6685bf0ccc5d191ac85bb0b6c58e82dd23da1e7c81b904114cd0b4658a82db163a0b4449182df163e0b743d78ab3234e133c18e8a67162e19342ed922085bf0b6c58e8a67236e225455942d185b62c741688ab3080e299a168c2db163a0c6442382d10c521dcc4ef84f9163e0b7480842d193520a2c16d8b1d063206c458a86770f3e40dc3c78b1f212e0b4216ec50716290b6e58a81a50d3a2c7c28385f716364c5458242d1857a2c6a167c43b09fe1daa15ec58f16310a563a986af0e824d2c298816f225504c62a8813083f30a3414a4111822207e215dc64b227a14242209090845b08b4463400d902600320b8c1711cca36e40c58e4282e30aec6e281711ca10aee0bf81751b6d0ace09e813f15c90ac629b80008553125420a860318910a960548b5e854303b42b341318a920002039c351026201ca14fc3c10702008a14dca13032d072e19881ca852b073c0194289844217142e6910927810a1e4c5899b139d099e4919053141909864dc8ac084af14345d041298252424c17f40018d42000212ad44b0035) (ReplayFast.packedGroup 6 0x9b44db4005800a1a845e640058012149404d804b000a26f40c1804b0012164c13088af145d060e29289bd0c8217dc331843b0a1a1ac42d38359059e164c3da87b30f62185c30586e721fa0a64913854312f5001604d804b001217dc331869d0c1e04c40c186830f6a1ecc3d886e70e6643f40e5843b0b4e113c91384c90eaa09ec141828102760ec41d983030db620dc4c88aa10456001448586d90f02162c2cb81f08397026c0258bad001217dc34e860f03061a0c3d987210f6a04c429289cf15220cc42c5805517662df432c81cb129a08ac3b2801f034a03cc74d833f1cc9072e30182ea8307002432689b1247228b204dc0090396026c34e860f096a1fca04dc0090d3a072c30787f30f661c840c18bad1522162c02a8bb316fa026c19c81cb03062eb4004869d0c1e1fcc548858b17661ecc390805516fa0a2c47c80328397060c00481cb0f66190411841cb8c82438421881ca846314944de87330e92164c5c3858f05b2159c076845d28a210ec5bd92391755060e0d880090a4a179c10f81830672159c07682310fe61ecc15889bd2a0d0ac6004869d0a4a0a2c2f3821f03060ce401982310fe61ec487e87b50dce06d42b380d9067e0cf418e8b85129a273c54987fb04464f041a880a108f9060e29285f723e6060c118813b0d061ed43d987b10dce1c8487e922703960ac454887fb00aa026c5be42b18e9206c44de8b872a0e0a8616c82a0830718fc0c189b085232d244dd844106621f8a13cd3f10bde08ac35084f10b4a0f443129423235a31b419e80690c25098602585931519095613c829f03620a444cc89a10c8a09844d18255134a449c2c987b3133e1ccc2f39489132d095613c826104a909e613c899d052214144cc426184f226744d0826105222b444cc4261853e1d6c88d91a9241209844cf429f852226644d08279133a12a44b88505034a0a7c3d089a2853f0a7c13c899d052226644b88b3f0f661ccc934899684f30a4435089a3133209e4152c97f09710a7e34e89a4852326842c787a284f31a7c4d24261a3ee238a12ac69d1345091632686630b4e0afc30a415b828e010a04ac15b1f1100fe04a803e843303cc21d813f0d36394418e80d926e201ca10acf1102b63972101c11b0091074e101891082ab055455881d316221a7458785d5134e1b54532415583a62c440aa8c5b05bd05560e98b11042a2c3c10c8155161a091455883330b1e430c58587a503de147c8be8721191e06ca122c215161e074c588821902aa119442c85050baa13044d394dd064a282c53284650202024c1228ef28433074c34f8b10842b074c34e8b1083a7269c58681d3161e164c584821523ee2484532832d0632200210ac1d3161e282c12a831705b9074e2fb8b0d0c82164c58481d30096085455841d3961a164c584915f24fe43742f386390432074c3b386030b0909561968a6484332c2c2c78b0c842b282c13f83092675080e47f80f1126d06ce53981a116ae26cc2ea80570daa2b020d0c69d16b2098402bc1b304062d544d9821514e608645ac832d265a1ed42c78b5300ae1d5c37386a105164fc40f385ff125e146411185d904da0684997860d014213c4116c41f076a084210ac21916b226cc539832d16aa2d5c4c182150f6224bc88d92088433080c4d98681066646dc8568009043229cc497856116ae452c5a94203840608b40048b56845b285c18b867104062d6419989b314e60cac34f8424840726cc19885ff142e2d5412a8b57040608b212acb550096253a116c1b3125d015e4d9828b036247cc18192bb00ae0c741998a730b8a079c5a0810116b2192c2ff8a390ed21ecc5aa86f70e4216141bb847708f2186432e82d284330a2c0d8866f0666195484b91f30136046c1ab42118c060d4420c41b394e608641168b570366285c279831704aa08445ac42558666400419589b2836746dc0d98b58845b2d5410f894e84331a8410a869f16b108565ab8a73042a285c18b832f100108565ab8a73234e0c749f241b38d022d5c8fd91a7099e0c745a8831519ee2d4c0d981b506a10846108879f206e228c0aa42118cee2d5a0d9c15509e629cc19781a50a0e0ae2014c1b30051080e3208382818f031c04041e98a7215342a8854902bd037615a80dc83c3127c295400f801e0a420d1c00f061d050e00781428307003c2ef415f801e0af20a8c00f045903e6007829e81df003c12a4001801e000200dc00f003502f6007868680bf003c02f40ad801e1aea027c00f009d001e00780068137003c668407b801e068a038c00f0f7d0176007835c80b7003c10c4059801e1ef202bc00f0f75011600782148087003c3c64041801e0c1201fc00f0ef500d6007871e8057003c37c4025801e1b8a011c00f0045004e0d881e109e5004614282b0801f016402b80450022003c01f8041054a06b404d801304ea052c012401380b2015c15281ad007e01040158035002601c454d40358056026c152821100ae016c1ff81e902be09e2015c09b0cde084402c805700b6017405693891a4a2a2c2f8807b00ba016402b805b015a349404d93890be24fcc1e382a5035a084401a8011001e00fc0208013017605449a6834101661e4420591fb00861ba41c7833901ee3b14101802b069602f42b588a480e301c410840ad854a015c02c81ad002202b415280570422)) (q (ReplayFast.packedGroup 6 0x109c092815b10d104960a680a5034a08b478b812501b20c7c19a8156824b378475380b306720cf47868f0b022a083c17486ff026604bc6a783e91e2503461e3860f034a107c1ef83e507f610042998f1306ca3c546f0875b0eb203641b090fd206e2a04913818f06fe2eea027c69d0d42078c291804b02620eac002814d045a06c41a3833f23a60d1413f83df01a210041de81250442013a13fc31f1e82182c79341e38d420294002814d045a06942788f1b068e435c9e4885c835f0294147833f21ae4f247a38f4d08462cf41948aba80971a84052869d052e007c0258005045a05343078f3f061206bc580404b8d420a5c00f827f0012012c03888e526ce0a5c00f80a5034a141c16f834723a64ccc14a804303c60f8216fc6f1253a1cbc065886e852b0a5c00f80a5068e435c8e983452792010c0f1892910ca108c3c2427f8d420a5c00f80a50d3a0a540d2827f1602141c4728abb26ce2b2421180f31d422e9c732427f8d42029434e8295034a04ec14b801f061209fc16f82f126ce355474b42df814a141c2828b9d20b213b459e93671aaa108c72d8ba71d210a563508297003e1a744b08297003e029410c833715922aec580879920aa2b5210cc5070a0a18f20d7c14d045a04c4340860f1e7e0c24564821915c1047e52b8a5909fe298a089c2df154a044c08f84c08227263c08982df154a1a5c27d8aa10d3a2a8c0d782e7152a477c28f8a83151a191425490c1052a1ea2089caa105ce2a5408985010a0a2a34541849713c5044e089811fa4720e4a089c2df154a2a840898a5b066607bc4f1411385be2a9455082e7152a2a0c254869d035e2a8c4168831064a537480e89f9067a0ce419f80931fe2044c7fe8f9d023e3c14138826f02de0b947a884270ffe409a173c2df0d3e2a9216fc2e705be2a8a173caa10bee1a8454a8507034a4c5453b42dfa1861e7c81b898f0f0e2a82168ce4102ee370a131c2631c1e097470b41a388020ff2077c12101de068a13dd2f10a260efc27485e925ba10bc1f992bf2751060e0c18193032a06346e341cd9be6064475b4043845609ec07380c90456426c168806d039a3364073933300ee0324115804321e6003c642404392b2010c85142d181ce0324115909b266601dc19f8f1f234e46b495286250526008c1b4937c84f70cfc180424780d2091a073c25101ce0b7c2b382c9045609ec31582fd060616d43f481cf01b60b441fc833f05cd0b4603e87ff05a2008c382841285cf1a8c0f480d9111d0b4603e87ff0702008a15fc2bf05a22c9213dc27b01cf039c171c22b0ec909ee8fd81210cde06c408d80e705920fe435187e923f609440e7804304f6469a021c7230086135c9fb427b829601f406c81e9067e223a073c5b505c60b241fc833f20ea46b435182e1108a039c2ac827b0e250b8e16483f90d860b860f486a285bf08ac567825105560ce417e42dda2e61ffc0358388859316d419982c885a7052c03e888e8593531c8d641539e3e227a056d059015900a601480a4812b0a3c0b8815301290afe2878266807300e42ae40418082048215ec2bd0a1a143c49d42bd92a2142c4a342bb8c8a12a414a42b986ee0aea15acfd51fd2097c715415782ae291a0ffc6d303fd05ae096885282b710440b5402b8056056a158c4ff05cd039633580e4805b050c01642a782864dfa14fc14310690a661988993062e10fa148c32906620a7a141c28306220d52141c8fd06322982126c2f904990a06195832104a909ee8d690752632003a13cc33106562ab2130d3b51071093617f82932379028e05182c8842b084410a81650463368c68e81911a8d02f60d8866d021e02f2116c13f027a2b820c2c2131dde3cfc0c2900284270cec79b81931d5901160c981951ba100d602281a3042600d2096d2bf103a0cfc096822d103a030c9af8f4501ee1a7c12c412d825a207210fc55b049a104a063c403018d04b619f822d01b204b410f815d030a4002096cd4b02ba3bb207bc0c3025a47cc9c780f6845b08b44f383bb02ba34e2116ce4f1aba03b4044816513cd087e6a58d5d030a368210ace9b1c7606446df4211a0063bac0c88e1e83e307c4108817b02fe351c95f8dd284231a3495f8da283e33e447618d6903224afc6ff41e7811216e20e5c0d9274202ca0dec8c10307060c0c581871ba5060e6f481911d5d055e10a815702c2392a07fc83301b220a2053d2bf06c9026e775833d1db1015e88e8006809b05fc71040058d42026c2c98009000a015c08c84ff27fe449c3db86cb0d5e1ec487e809b05221b6c0d2813f05c601342c5853101fe10dc5b684a3070d026e00280570d42029c13c809b02a9029e002800900ae1a8408c869d0306012c10f80a700ae046427f93ff224e1ed437393f10516079c4dd893714f617641368223065a0d9c9e081bd0fc9029e08c93ff27e20a2c0f380a6837b028411640a780ae13fc89387b70d961abc3d890fd0f6a1b9c2fb81a5027e013449585330dfa111422384b30962107c21483a90766225c171819b007202840538211037a163c53c41bd8b1e0f5449a87810b361a92053c7db014e1afc2cd86b6830713fc2fb8b670d621ec43db90fd0d5e1b2c0d2813f009a2b4449584370946060c1718331136d060e5a280ff070e0d8a04dc009023217dc21183ad037a0f3c3ab82a705c2) (q (ReplayFast.packedGroup 6 0x1df42a2837c808f0c44023801480eb098c15a406381ae06f41b68df480bb061c0c58ddc8007445c06c80e12126000c361403d8d0a0e8a019c0050d4500260b68052800b017400280090d0200cc01e85810a0e0694031924b0f6e1abc0aa89bd0a61018e197832914a500f601e801f11ca00cc00480050b3e0694283803d003e05342fb837b00ea06cc09f8f47067e095a002c0330012190408c80050846141c83d905f224d00160048033007a001408c801f11ca17dc1bd8154807b00cc004803d000a04640d894b7051617dc02e85d102aa4cb44de87b30b26118439982d90b1e159c076868b08c60b6c1ad861b22be2cba02ec119001200cc283805c807b00cc0048119036200f4239806301160274066950d0b26163c3d98ab7032e179c4f48497001200cc06682da813b002428381188117002408c850700660024078847300c626f408c8033001206c414b85f7019a54342c99315103e208c2cd85990f66044c0d481a70bce0b94a47406382aa0464283811900bb108c968950c807b002408c8033007a01744de806301160a1c10b832d14ad022e12285930225018e320806308760b3c2fd88030e6e51d2031c59310f9017601980090232068403a82b10b262b1201ec033001204640d886410cd2179c99784f100ba00f42fb81d3034213fc21885d90f6a1b9c03a82b104aa088c136858f05820d9c0cb80a1083e0ed40dd8775157e018c15c40758eda4b1c1968a54807b00cc00481190c821a0401e843d00ea17fc193832d023e295c341843b140d01d612a8287061a13fc17a8430807b002401e825505620a1a01ed32f0bce00cc00481b10c8219a42ff94b30f661ec439989e921fa0a8c01e858f22be0f6c0dd829a80131a84004404b82f634f2004c1190096022c04882330a4a1a741e38033084603442c98075013a1d1c9ed8009186636c4254932f17250026045823300960f1c048842301a201d404e93db001241640a690590d3a00241598d5c813b36b47de809f013a01a400c932f03b901d6019804b0846022c04880d10b2608cc292869d078e002433e867b00ea1d1c66484f104b603cc0698d99061a2bdc5658ad913d21c940ec40f3a0aa146c24b813b0fa6024418682251b32367483985290dc101d6079804b0846022c04882330d3a0f1c00480751b2e361c186885e81e7012c211808b012208cc292869d078e0024019834728421f743fe8d9704020c346d589bd1595034602584230116024411985250d3a0f1c004803301a201d40798d971b0e0c341a38acb0fba1ff44de82011b5503ce025809104661a741e3800900661d1c12d89251b12360c4de830d159503460df804b0846022c11b80d080eb49949d293db00ea1fba068c04b011602441198525078e0694068926527b63e0a068c6ad174e359a045c0d101e61a7400480330b26043408a808b23ee2bda08ad1f7022504368fb8b6a81e71a740048033123e043449c40d18096108c34e800900660344019800900961a742f78115128a012c11a81a50846149434e803301e614d44de80d30366125c2d040f3861204f43ad904f0d8a536c0b480f3137d04562118525159628242c989bd01e6069457b85350c72541c3ae40d18a4a247c49c88fb0b1226f407981a5027a05a429a86c50eb5013e24a82f304e9012e34e800920761a8402780d10066045402780d10246046402584c7001200cc997805d003e05340b3850101160cdc5104123809604642638009024624e40a0830d029a500c0d283231e6d048e019808b098e059a08acb6b0116044a025c1150096272a08ac1a116d613b499740d180122af4068804b15c9034600486a115de00cc1178aca816f069422f404f8b2600ca025c4730d420902019c69d01a20cd4068833d06720cfc18e80b70276012c098804f08e61a8405281a50362002414585670a0e075c01980d90f6e06d435786cb0332066c08a84d5255a075441d88e9135a09b4494411581423df423e8f630596097c4c840d1816e012c098804f08e61a8405281a50d3a19a4068800905164efc2fb85070db6170433e84d524e23e4420f82530929034605280d10a0e14145808b3d173a48e455683c512d647dc7c98bd881a3512c09d80a501a22c0459e842320f61d6c362811512d64ab48fb915316ea2f641b9835f063e405208ac30d2061034605281a5022a2aec4d682cd14d902de0258131009e11cc35080a5034a1a7410c80b7027a034419f812481a302dc09e869d0d4202940278219009604c423981a501a2049418e812f0012048c2fb92710c1605ca097cb01075e2aea092d1f316022aec08ac5f70846181c93840d184d60cf48f98b01157617dc2eb40b78d3a1a84052804b0262069406880b7067a045205bc04b02621a8434e80d1014a069405b8339022b47cc18f8f10816f034435080a5034a3c2c0258131009e11cc34e8f0f04323c341a4831d022a47ec05b8566822b034454e40b781b201d47538d4f022a08ec05b892912d617fc211927081a31a7435080a5009e0864025813108e6069419f91f3035e435c9e480a501a2108c0aa8b3d1576146c19491af04cd034618f8f40816f02dc11d8272809f1a84052869d000a08b40a6860f009e0a3c19f831f1e8d013e025813103c60eac2f68005029a08b435080a5034a1a74334852308ca013c78780d11e2e) (ReplayFast.packedGroup 6 0x33400a865723be48e43dc8339032e07ac0828f5d036a0e7a066c32b0202141480286aa804319ac05085f90022069c0b48227064a04f414280650e121c1c38586e70dee1b2c066869f014a069406a80150cae00840f292390a421ee40fe826902da087432882d681ab04042828198819b069c34f8131061204f40b480a1044e019438586cb0d5e1c2437383250cd60044052801f034a181406688e9033606640d7825f02020ed41148015247207f47e840cd864a14142808015030e125c0b68651032102860b3801104d6028406a869f236e0ccc052801f026241d416481a523da0c5c09d895e814326440b3889504a900460088937002206cc2ea88e721821e7c81b80a1014a1a7c4b5820b01ad02860d985d515f6246c86087a90d5e1e7c81b878f0cce25ac62d801481371b6c13c89ee8023004404d810b04da033405082450221028613c82230bf209b42ec831902d2055c88287b50dce1d5c67782c104ca18340b680a103ca107c3018495002a10640c383a916f10446019833f067a3d9c421800327390336008810b04f209b404d82330246044412280cc822317e413685d904660c64088831302d204c488290ad0f6a1b9c3ab90d30511048e008810b04f2055c18c8245200103367ee9003068e0334091410b802203564f7816704122642066cfdd03ce4f5c6ca409b8022026c28b80328137004400a80d504da03340ab8aad06320cac0808033013607a42a2911701b220ca066c011002a035411184fb04661fcc36d87b50dbe1b9c16080cd068e1f1408580a1006607a419e85e2819b09b400a84fb006607a42a2883b0112090c18c831302d204c40808093019903564f782a502cd00460df82ed0022176411981c30caa0c3457d80d4838706fc0088605064a17646048afb0e12070c0b441bf8022088c13681bf0d3e17648ef860504ce069c52f82810af21e9c3738cef032e195444c426780c2532c906801f23e6492409040119322004412a8167037e477c00a8029137508c600f920c8023264419082ed002106fe18e8333067a1a7c19f81bf0149070e37382eb28da05b20dfc01104da070c0d38319037d070e136830d037f06947b3401182ce264400882548353147c40289e08323089c2fe81eb0dea06441344015802a08c40524015938a06a40df879f2102005456a90370f1e2e7403081c30242277c1998041249247ca0e1c0610a4a007c88841bf838606fc56a41c38352070c8f681308387070c0d4426380c2277a12dc1e928c9095e0309110846327140d4869f173a0cc49f28a84838746a49048b8f099e250a0dfd3bb035105062d794150d85018634f811900c206fc0e140618282018425484a514f5070e03085050c56195c3478691203a0bfc8f28f0502f2063c7ce93131c6106fe32b84c082831a3c199862b0282018432b82ff23ca06fc1a3834523a64ed49898505046106fe28281a50385050619991ac80c3195432b862b066646b403089430b1e2502030c1410caa195c30e920906321e9c36f81bf04ae270c4eb859300c2099c5008b8c84af163c0dfc14124121e9c36f83190caa195c30e8b95138a275c030858b04ce06fc9cc8b8e8283195c32a81410b1e06a2002c201000900de15f8036847706441b542319e3e07d412b90031fd21074118823b01ad095e12b825b1dde3b7c76b8ee904760b1406b425b831e385c70e8e2304760b1c06b42579a9a063c6914253829a025c06d8566849303642f140578516015a004c24b05f63cfa002c005001100de0028036848b00141704241800a226a03cc00500f108f60028282840f00141034239800a0a62009c0050025079600281e4822300140884237800a11d2016c005005908d60028b02845f0014476422d800a25b206ac00501a9089600284e0844300143324219800a092210bc005054d080e002829e83c700142654053800a014a06fc00501bd076600288cc83af001446841d5800a27420e9c005138d06ee0028bd6836700144b441af800a2cea0d4c0051735069e0028afe834300142794187800a2ee20bac00515c505ce002899282df0014557416d800a2f720b4c0051555059e00289ec82af00145f14155800a276a0a7c00513e105060028b9682670014519412f800a13e2095c00509e9012e40d812b02ea012a095cd4d02de357a092c83304061b0a091c1230302063478741239efe05d479b40fd82564afc07e807281eb04ac02480ce8053001407a8055005103d62ea80f5058643043d287330e9253a4a2894190542260207ac0f513dd015686187a50e420152014c69f0051047e88b86850a2104560f48f52821b382420d8df301b2283a079c12d0835035e00280f3121e035c48082a5121903ce079869f120903ce07980d781ae125c484858f1215035e06b890281e70014480890d0a0a242c1a68ad081af001448685d5231e035c487890b0c82180447040d7800a2384486869f120a242c06b80f3066623f2079c005121a430c3d4850123be0aec4804035806a03cc6c282371ae903ce11e823b1f4900d67d78fdd04723652002c6a1000900860108019006903c60a891a481af053c069c79f218502de09f80b6803b007c0d28f88802f007400b811b0049001e3e580db00ee18a484c876500ce001c9d940d1868e010a066cedf02863b7204fc1e920b1027648e8f768117)))) (q (q (ReplayFast.packedGroup 6 0x12c052803d0012420c00e804700c24afc10d40a7918a0432052c4fb0039011e02583650096420c01e824b003b012c01e801d2106002402392bf014a207200ec04b007a20cc0f4801d023102960f4801e80970cfc050803d00963cfc80181850312420c0528e22809700f4025818b032a0cfc79b404b814200f405381270095029e01e80a71bce030c95f833f035a084c0f4908313cd029e01e818d067e084c70f9083257e2572052d2bf142902862a2801e807b028401e80a7014a1a7c0f1801f016d029619a80a1007a029405382350a1a0a3c05681e30286207441992bf08fd02b60d280791e210286050801f0025028634f81ab068e08bc2a280ad017a256405040bd8fd20282056c235014a029c2868114814f029c4bc8132814f0c5c1848174814b04f409f8207062e27fa050c1e909c500f601e8513003d00f607d80a1044a037c053803c814303ec04dc1e910650186125893d2106029a028c0a501ad013602080328053013401480510a0e0552028d0c30f3e40dc283820b131900a6014804d0a1a027c02881d4809b0104014804d13de01840e489ea80c301040a78029009a027c4e989bf070a26ba026c9ef13ba14044e9849713d500a6020804d0052053a026c50f009a074a014c041009a26544e48029137d01362878209131100461df801080830ccc02683430082018490680818d3e007a020c33300c2098c8f9804104a5013604083330d3e095c349804d068a1a7c97a8567003d02061998061241a02043378349038a1894094400d801a05e40be825d1b9502060408061241a02cc10b85e281031a7c030920d0d260134030851f24ba03a4090801e80ff064c11d40178cda005a039c5b5081901c619f820480a713a413d80dc8063014c0188e2302fa400a029cf7f1bfa06547c4404f8c0a013a01fc153264500c60c094f88037386c77281771eed004e00d8127035a030c19f8013007e407c71981891ea5006e19f801a804b04b445c401b802604b401840138482068403880530c4618bc31481f7025e0ee400b801b068e004c0648019030a08bc1a280bc802709040d0807100a6188c3178629021e07dc09783b9002e006c31a90d7068e4a5c15b8013256e01cc00cc151017d004e02986350c4618bc314810f252e0adc12081f7034204bc1dc8019002e006c86b807f004a17c4009407f87d603c4084841480270ee400d90d7068e0fc41b88013004b01c4039401980e218bc314862303ee18d41a380c3257e006494b8025056e16d4039c22f03090066038862f018618a431181f723a64a5c18386350be217a4054801903ba071c117804b867e0612012c62f0101008e95f800906ca001606c80c5014201cc19e8023018a4afc05081e9004a012c0568004809708bc10c8333034a026c09c4025a57e1fa42da812f017e08a40124005804607a409780c5257e028419c802303d200140ac80d900fe08840d2804b027205742938f1707c6031a03fd2bf0fd207e405f802580fe00940d040ad80e20682011c0c5257e2074422807d01b6008c0a4814b02a6034c100855b066602b2069c0c5257e1ffc40e40c5860e4bd42a8812c81434cac8b9409b8a0e08b2049c07d01b6040c12b814880bf017c9db80ee80cb01941a780c5069203f404d92bf01ce3c7c11f809301420f8448b82af0de1028606b80a1014b0cbc19588ea81370184906406580ca4afc07e87ff27aa024c04d80a19b46058c7c8409b90de05e40b18d4c81273bbc80181791f11019663a80fc80bb01f40708f1f01f2445a02ac0b322a6178a009c5b500250136030869923e6007a023c7df1032197a01fc03f1be60634714403f832a062c7a24031917601740e6402180423c6c704818b1f3d00863a788a8802b17c48d1803f0045004e0a887cc802304bc2714007802202840098021008e00c4019826b000e04c413e831723da1e943cf82450dee1b24032804301ce40447c392bf0099001e0088013008e0084019826b000e145c00a80930202182c0a185411dfd001e8fd822b01ce01542688567039e036c00387cb048a016202ac28b001500c602380a100420cac0088013045619bc0ab930d0f6e1abc06984cf0376162c0b68031014a141c47485f5035d00c6009801101a647ec09d829700420284195804702ae4c343db86cb0f661c8437b864d03ae0764138826f0bf209ac02a809b01aa145c03280150c32040436684790062067c1c8825f100e0b5206ac0e7257e091406640d380420284195804702ae4c343db86cb0f661bdc008801304d604c413e803300aa019407392bf013607a4066c0950006223a04dc50d0a1e061c04f801480cb0cac27d85170286005408086ab04be067c0ce813b02d501562a28042808f004c02380108043004c05080110042011e34f91b706660184118402182d2026c556811d1522008409891fb099e051408980570c7e4844a594021862e00cca57809f1361004e0508013063e0084023816908422ab2023c13d044e17e4032879d0d12055c3d593ba8043069c58093e514bd004e01080d300421a7c05280a1008e297c009801500aa2b22009c0cd014200840238a5f0d3e02940d2801303d61e8a009c6570e76297c91c85210f7215d40cb8f6103da004c1bb85d2819b0284010804714be1a7c05281a50262007c13e831723da1e943cf86f70d92) (ReplayFast.packedGroup 6 0x24020866f00fa000c4aa855b25624afc05481b700ca06c414590ad0b8a173435e821f006e0af404881f08033005498981ab002a0be40118009068a000c130821504a61d3200ac019002a006400d800d0042009c07b80f2804f13ec95f808a8037006400d80d90012498c2d74021803200240de8545016500668f98018801300240264019803e0032004c019005e0034989834700460c7402083450086002200cc02f00460c74006801902be1ffc00580e1004d006618e802f001a00ac0108349063a00bc005800d0042006478f8065264606040c980291d760974398402b805e4ac40064027804e052a00cc31d003200bc02083450686000c07e802b22e2002a015c31d01fa008c03287ff0302064c01486032472017475e826d057900660178023063a0104001803b03560d3c006800984a6006417e929b01c200d40288313001100660018023063a0a4c1268019007200aa01dc31d000600bc1a4803d008e18ac022830100760082023c0030f8a0c7401782ff05fa011432c9245004101162e28582807b0c741a48f1f010d00ee8b890930f8a0d22017c1e90a8a010428b803b222e00f495f802f11de497201ec31d0bc500ee09680a6807308b408e88f2804f01dc03e800b01b2033a00cc019004d00be0118032804f053c195816e8037145c0064007805e036c2a08027005e03640a19445005e0364305853f0672001c00d865d05ee0272018c1fb00064eca017c1430a2e1b0c95f85410a7e0ce488b8047288900ae01a8027a4ba008e34f825b0a2609149fb90570c6a008c01392f5068a054c15b802b0009009e0118513048a4fdc12d809f004e057c154848d22e5009e3ff91170015008e289824504b6415c314866d067e008c05580d902be1ffc4474023867e0ce4122809f04b6144c0f98005028e047c44787ff015212340af4021a7aa002a00ecef102f63e2a00cc331065e05ca000c14d000100560a1800c80170054005401381de0012006c019003a004c00681e9025900760008019003a0934002401d80020d140834019867e00060098019000203fa00cc0190026152401040198032036400981e91051006600c92bf06f900660f480138032068400e801301b20df495f8020803b006400981a11051006600c83bf09ce1124342401980260e8c3368022802b007403f8dd302fe3b0a006c18300c5002e01e868c8007002c27d8041001a000c19e80e7002a4afc01981e9111e445c04f8710802b000c00584fb067a039c95f800d008205c4076809b0065000e001800d801613ec0684003a0ea010400584fb001a27948b98031005200cc0f4800306560062001d075001600344f2917300fe000c77a400b801a005400f85170286002c19e8277068e0d3c8f285e28033002411c831702dd00560058041067a0d1c03282450f59002e026800d0016010c07392bf002a00040664015812a4c5c0f4820c8017003428b803b222e00640a1822b0a8a150429f80450d8601dc01383b700164a7484d8293002a0aaa013c00d288a001c05d804104660d2418e82ed00725074535820f009618240178e631f363b34013829d072e4f642bf870f02020c6c91e8a2a80973a7c0b08f96808f001c305801b0cba4092022c00d05c500ee28b814304560c0c071854501e500660a192bf0032297483a401980fa006428993f08033003495f8247015100560e8807a801b00348fd814500ae18a4020806c801b08ac856833d00820a2c8fd90f300160cfc2b380db0f96005407382030066150441e4009887e27f41958980800b001419f8005014200141a38009001a08bc00c93130075006600280092896227c0a686d319f6038408b844902a2016c02c801903d2474a01dc00d000a0d1c004944b113e053411b803b23a6078c01f82350a0e07d403a403f83de477c027403b800a0034004874d029a1a7c02980792666085201ac211008a3bbc0c78e22801b001400482f900120534002944b001a07bc8ef9313009d0036002834500120d1c00681e923a6227c36982590e9a400c10892bf018601cc0ed8035014623d428388fa801b05341df84df217211445f3825904210016002800928960534025804723be07bc00693d5009d00360048005009600ec023869f03c606940f791df0692123c2bd8731046e00fc459800d02ca07c2006c25d001a4afc0e04047801200140a680610692123c023806d8066091482b406180120014025803b27aa01e49b380f5019e038404481f0809700140408009029a1354025880b052202ba025c0050012053426a80db17ce092201dc03117ce31d495f80db007500662da806f04a1001600c8004805f058416840198012053426d84d520ae007a002c33d0012227c369804b045e001400c80610b6a09443f48071213a00bc036806f8f9a077a030c1fb022e04da00cc009029a006402493cf0e5e03a41ec84de80330014025822f067a0184004944b2106427498b80db111e01bc0338001003210d2030c33d009608bc12880050d8620840f481e3034a03ac0da823704be0702002c04b00121b4c95f80050ffe01c2025c33d0012012c5f392bf01b61ffc09a404b8012227c0a686d30fae420c070915d022e011c0388059010a020c2a683350d2a02e484983e30e8d011e0a686d30c4618a426b8124807b0c2c45f401d80fe06040ca8dc88013)) (q (ReplayFast.packedGroup 4 0x74335804122a61a4c3478697001a0d9495f808f001607141a4400da2a619ac0d880d9005a0264005808d257e0a3415688250692056c20080870de606e4008823d0be204aa000c04d001a007400b8033002619ac00281b100021a54348811b03fe0f8c0974017806600440a640138026005c08c40018066004c000944b007d005e0d2850301b2045c3ee4013806600743ff8c7500fa19ac00280010126135c0088013002d0076012801d0d86036c06c8033008205345f3851f111d007601286d3257e00cc02081fb022e0074347888e804b0034019881d10661a5c95f81ca8017015400540218342009200ec0050362049200dc00d0033008c0a640178de602d400b814d257e2f9c06d885109aa1d2a00bc24f0039004e19c805e8023107c008851f256a004c00b851f256a004c1dc804113c2512c03e8005001e06c484b82dc8027147c020866d0cae4154224807d0025005e28f8629002e135c00640118082107c302851f0022125200bc51f02321ee40f04011877e001409780110362137c5f38629002d005619f8009809a00640f480150a2e445c00483470161002600a80190a2e445c0f4800922e615142f14009801206ac1a4880b091e036c0118096803307a400a80190036002c06c92b102be000c00481408037006401181e9002a) (q (ReplayFast.packedGroup 3 0x2488b8005000e008c1694007800200140f48541000e002c19e883c800f0004002800301b600c402480cb000d002e00580008013000c06c8001000a145c001820102be07a40d1888e8007000400180058a8a0cfc004801a800700340008019001a001400081e900064ecc361400d81360002002c001035600040f480050d85002e0048018800b00040f480c9106601ac03480670182032c0649093000a00040f4888f000f00040038008800b0064000c005067e0002002c033008200140d88001001603940d4802080170104a25814d0016147c01f400b802a001403e80c3060e003c94b82b6800300cc000801f0362) (ReplayFast.packedGroup 0 0x200140038003000207a406c80f2800f000c00081e901b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32528 : (runProg 6 (evenMask 217) (s32528,get4 s32528 0) p32528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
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
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h56 h58 h64 h78 h79 h87 h91 h94 h96 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32528 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4288,(R (R Z7737 u46 46) u94 94),(R u1 Z6 1)⟩,⟨(R u4 Z973 4),Z5333,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2012 103),Z6002,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2843 117),Z6938,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4614,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),(R Z5474 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2221,Z6306,Z2221,Z2221⟩,⟨Z3211,(R Z7114 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z512 15),(R Z5093 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1497 u94 94),(R Z5585 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2405 15),(R Z6638 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3586,Z7280,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z715 15),(R Z5207 u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z1802 103),Z5795,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3830,(R Z7445 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u91 91),Z7803,(R u65 Z33 65)⟩,⟨Z1023,(R Z5381 u106 106),Z1023,Z1023⟩,⟨(R u56 Z2042 56),Z6070,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2932 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,(R Z4661 u124 124),Z281,Z281⟩,⟨Z1305,(R (R Z5496 u91 91) u124 124),Z1305,Z1305⟩,⟨Z2241,Z6382,Z2241,Z2241⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7160,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5128 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1565 15),Z5682,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2444 103),(R Z6727 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3671,Z7315,Z3671,Z3671⟩⟩,⟨⟨Z758,(R (R Z5232 u87 87) u124 124),Z758,Z758⟩,⟨(R u68 Z1853 68),Z5817,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z6852 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3874,Z7501,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4414,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z5403,Z1099,Z1099⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7049 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4698 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1343,(R Z5543 u106 106),Z1343,Z1343⟩,⟨(R (R Z2292 u106 106) u124 124),Z6474,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3417,(R Z7192 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z609 14),Z5160,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1649 96),(R Z5753 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2488 128),Z6751,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3722,Z7364,Z3722,Z3722⟩⟩,⟨⟨Z877,(R Z5278 u87 87),Z877,Z877⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5840 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2743 117),Z6895,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z4134,Z7567,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4577 u106 106) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R Z5429 u91 91),Z1137,Z1137⟩,⟨(R (R Z2161 u46 46) u58 58),Z6222,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7077,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5058 u87 87) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R Z5563 u124 124),Z1403,Z1403⟩,⟨Z2344,(R Z6550 u94 94),Z2344,Z2344⟩,⟨Z3533,(R Z7238 u94 94),Z3533,Z3533⟩⟩,⟨⟨(R u14 Z664 14),Z5182,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1734,(R Z5772 u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6780,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3762,(R Z7419 u46 46),Z3762,Z3762⟩⟩,⟨⟨Z915,(R (R Z5300 u87 87) u124 124),Z915,Z915⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6917,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z4220 u87 87),(R Z7647 u94 94),(R Z4220 u87 87),(R Z4220 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R (R Z7755 u46 46) u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5339,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2018 103),(R Z6013 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u56 Z2875 56),(R Z6942 u46 46),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z228,Z4619,Z228,Z228⟩,⟨(R u57 Z1254 57),(R Z5480 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,Z6326,Z2226,Z2226⟩,⟨(R Z3235 u64 64),Z7122,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z5097 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1506 14),(R Z5666 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2413,(R Z6658 u46 46),Z2413,Z2413⟩,⟨Z3594,Z7294,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5213 u87 87) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨Z2665,Z6824,Z2665,Z2665⟩,⟨Z3835,(R Z7450 u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4341 u91 91),(R Z7837 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5388,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2050 56),(R Z6086 u46 46),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2937 121),(R Z7005 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4668,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1313 u58 58),(R Z5502 u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2248,(R Z6410 u94 94),Z2248,Z2248⟩,⟨Z3325,Z7175,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z580 68),(R Z5135 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),(R Z5690 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2461,Z6734,Z2461,Z2461⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩,⟨⟨(R u14 Z773 14),(R Z5249 u87 87),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6860,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3878,Z7509,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4488,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1108,Z5410,Z1108,Z1108⟩,⟨(R u121 Z2121 121),(R Z6153 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R Z7058 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4705,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1348,(R (R Z5548 u106 106) u124 124),Z1348,Z1348⟩,⟨(R Z2316 u46 46),Z6502,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3460,Z7196,Z3460,Z3460⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5165,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5758 u106 106) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2492 128),Z6759,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3732,Z7383,Z3732,Z3732⟩⟩,⟨⟨Z888,(R Z5284 u87 87),Z888,Z888⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨(R u117 Z2748 117),Z6902,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z4177 u124 124),(R Z7578 u94 94),(R Z4177 u124 124),(R Z4177 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4590,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z5447 u91 91),Z1155,Z1155⟩,⟨Z2196,Z6246,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7085 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5071 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),Z5567,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2376,Z6570,Z2376,Z2376⟩,⟨Z3547,Z7245,Z3547,Z3547⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5190 u124 124),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1744,(R Z5777 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3780,Z7425,Z3780,Z3780⟩⟩,⟨⟨Z928,(R Z5305 u87 87),Z928,Z928⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z6923,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4233 u87 87),Z7657,(R Z4233 u87 87),(R Z4233 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4304 u124 124),(R (R Z7763 u46 46) u94 94),(R u65 Z25 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z5360 u124 124),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u103 Z2023 103),Z6034,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2921 57),Z6973,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4637 u124 124),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1279 121),(R (R Z5485 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z6334 u46 46),Z2233,Z2233⟩,⟨(R u128 Z3244 128),(R Z7131 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5105 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1510 14),(R Z5671 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2428,Z6677,Z2428,Z2428⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1827 4),Z5805,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6831,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3858,Z7458,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4347 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5394 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2061 103),Z6110,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2942 121),Z7028,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,(R Z5522 u106 106),Z1330,Z1330⟩,⟨Z2259,(R Z6434 u46 46),Z2259,Z2259⟩,⟨Z3341,Z7180,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),(R Z5150 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R Z5695 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6738 u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3708,(R Z7343 u94 94),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5268 u87 87) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1888 53),Z5827,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R Z6874 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3882,(R Z7525 u94 94),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4506,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z5417,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z6186,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),Z7065,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4723 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5553,Z1363,Z1363⟩,⟨Z2321,Z6515,Z2321,Z2321⟩,⟨Z3489,(R Z7217 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z651 u79 79),Z5171,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),(R Z5762 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2496 128),Z6767,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3738,Z7389,Z3738,Z3738⟩⟩,⟨⟨Z897,(R Z5290 u87 87),Z897,Z897⟩,⟨(R Z1946 u46 46),Z5852,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2753,(R Z6907 u94 94),Z2753,Z2753⟩,⟨(R Z4190 u87 87),(R Z7594 u94 94),(R Z4190 u87 87),(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4596,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u56 Z1192 56),(R (R Z5464 u91 91) u106 106),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2210,Z6266,Z2210,Z2210⟩,⟨Z3158,(R Z7091 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z453 14),Z5079,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1470,Z5572,Z1470,Z1470⟩,⟨(R (R Z2396 u78 78) u106 106),Z6590,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩,⟨⟨(R u15 Z707 15),(R Z5194 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1762 u106 106),(R Z5782 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2607 u116 116),Z6790,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3799,Z7431,Z3799,Z3799⟩⟩,⟨⟨Z941,(R Z5312 u87 87),Z941,Z941⟩,⟨Z1973,Z5970,Z1973,Z1973⟩,⟨(R u117 Z2789 117),Z6927,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4250 u87 87),Z7679,(R Z4250 u87 87),(R Z4250 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4311,Z7784,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5375 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2027 103),Z6050,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2928 57),Z6983,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4648,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1291,(R (R Z5491 u91 91) u124 124),Z1291,Z1291⟩,⟨Z2237,Z6358,Z2237,Z2237⟩,⟨Z3263,(R Z7141 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z557 4),Z5109,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u14 Z1520 14),Z5675,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u103 Z2435 103),Z6716,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3642,Z7302,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z728 15),(R Z5226 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5810,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6843 u94 94),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3863,Z7476,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4362 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6126,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R Z7043 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5527,Z1338,Z1338⟩,⟨Z2275,Z6461,Z2275,Z2275⟩,⟨Z3355,Z7185,Z3355,Z3355⟩⟩,⟨⟨Z595,(R Z5156 u106 106),Z595,Z595⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5701,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2483 128),(R Z6744 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3715,(R Z7356 u94 94),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5272 u87 87) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),(R Z5835 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z6886,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3886,Z7533,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4560 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1127 u94 94),(R Z5424 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z6210,Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4728 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨Z2330,(R Z6538 u94 94),Z2330,Z2330⟩,⟨Z3505,(R Z7228 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z657 14),Z5177,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1706,(R Z5767 u106 106),Z1706,Z1706⟩,⟨(R u128 Z2500 128),Z6773,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3758,Z7411,Z3758,Z3758⟩⟩,⟨⟨Z908,(R (R Z5295 u87 87) u124 124),Z908,Z908⟩,⟨Z1954,(R Z5861 u124 124),Z1954,Z1954⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6911,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨(R Z4208 u87 87),Z7624,(R Z4208 u87 87),(R Z4208 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4604,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5468 u91 91) u106 106),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2215,(R Z6278 u46 46),Z2215,Z2215⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z7108 u94 94),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5086,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1485,(R Z5578 u124 124),Z1485,Z1485⟩,⟨(R (R Z2400 u78 78) u106 106),Z6610,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3577,(R Z7274 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z711 15),(R Z5201 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1787 u39 39),Z5789,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2611,Z6803,Z2611,Z2611⟩,⟨Z3823,Z7439,Z3823,Z3823⟩⟩,⟨⟨(R Z967 u91 91),(R Z5321 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2007 103),Z5986,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6934,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨Z4266,Z7702,Z4266,Z4266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4290,(R Z7738 u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z5335,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2013 103),Z6006,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6939,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4616,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1245 57),(R Z5475 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2222,(R Z6310 u94 94),Z2222,Z2222⟩,⟨(R Z3232 u64 64),Z7115,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z517,(R Z5094 u91 91),Z517,Z517⟩,⟨(R Z1498 u94 94),Z5586,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2407,Z6642,Z2407,Z2407⟩,⟨Z3589,(R Z7283 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5208 u87 87) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1803 103),Z5796,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2661 u116 116),(R Z6819 u94 94),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3831,(R Z7447 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4323 u91 91),(R Z7823 u46 46),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5382,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u56 Z2044 56),Z6074,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2933 121),(R Z6998 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4662 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1310 u58 58),(R Z5497 u91 91),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7163 u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u4 Z566 4),Z5129,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,(R Z5684 u124 124),Z1566,Z1566⟩,⟨(R Z2450 u79 79),Z6728,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3672,Z7323,Z3672,Z3672⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5233 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1857 68),Z5818,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6853,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3875,(R Z7502 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4418,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z5405 u124 124),Z1100,Z1100⟩,⟨(R u57 Z2097 57),Z6146,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3001 57),Z7053,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4701,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,(R Z5544 u106 106),Z1344,Z1344⟩,⟨(R Z2293 u124 124),(R Z6478 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3422,Z7193,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z615 15),(R Z5162 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5754 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2489,Z6753,Z2489,Z2489⟩,⟨Z3725,Z7365,Z3725,Z3725⟩⟩,⟨⟨Z882,(R Z5280 u87 87),Z882,Z882⟩,⟨(R u117 Z1914 117),Z5841,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6897 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R Z4150 u106 106),(R Z7568 u94 94),(R Z4150 u106 106),(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4582 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R Z5430 u91 91),Z1146,Z1146⟩,⟨(R (R Z2162 u46 46) u58 58),Z6224,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7078 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5059 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2345,(R (R Z6553 u46 46) u94 94),Z2345,Z2345⟩,⟨Z3534,Z7239,Z3534,Z3534⟩⟩,⟨⟨(R u14 Z666 14),(R Z5184 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1735,(R Z5773 u106 106),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3763,Z7420,Z3763,Z3763⟩⟩,⟨⟨Z916,(R Z5301 u87 87),Z916,Z916⟩,⟨Z1964,(R Z5872 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2762 53),Z6919,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z4222 u87 87),(R (R Z7648 u46 46) u94 94),(R Z4222 u87 87),(R Z4222 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4301 u124 124),(R Z7756 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5353 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2020 103),(R Z6014 u46 46),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6943,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u14 Z236 14),Z4620,(R u14 Z236 14),(R u14 Z236 14)⟩,⟨(R u121 Z1268 121),(R Z5481 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6329,Z2228,Z2228⟩,⟨(R Z3236 u64 64),(R Z7124 u46 46),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5099 u91 91) u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1507,(R Z5667 u106 106),Z1507,Z1507⟩,⟨(R u15 Z2414 15),Z6662,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5214 u87 87) u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6825 u46 46),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3837,Z7455,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4343 u91 91),(R Z7843 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z5389,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2052 u39 39),Z6090,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2938 121),Z7006,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨Z1316,(R (R Z5506 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2254,Z6418,Z2254,Z2254⟩,⟨Z3331,Z7176,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),Z5137,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1570 15),Z5691,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2463,Z6735,Z2463,Z2463⟩,⟨Z3691,Z7338,Z3691,Z3691⟩⟩,⟨⟨(R u96 Z804 96),(R Z5251 u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1877 53),Z5823,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2729 53),Z6869,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3879,Z7513,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4493,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1114,Z5411,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z6154 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z7059,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4708,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,(R Z5550 u106 106),Z1349,Z1349⟩,⟨(R Z2318 u46 46),Z6510,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3465,Z7197,Z3465,Z3465⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5166,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5759 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R Z6760 u46 46),Z2493,Z2493⟩,⟨Z3733,(R Z7384 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z890,(R Z5285 u87 87),Z890,Z890⟩,⟨Z1931,Z5846,Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z6904,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z4178 u124 124),Z7579,(R Z4178 u124 124),(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4592,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R Z5449 u91 91),Z1182,Z1182⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7086,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z436,(R Z5072 u87 87),Z436,Z436⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5569 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2377,Z6581,Z2377,Z2377⟩,⟨Z3563,(R Z7248 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5191 u124 124),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1750,(R Z5778 u106 106),Z1750,Z1750⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,⟨Z3782,Z7428,Z3782,Z3782⟩⟩,⟨⟨Z935,(R Z5306 u87 87),Z935,Z935⟩,⟨Z1970,Z5958,Z1970,Z1970⟩,⟨(R u117 Z2786 117),Z6924,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4234 u87 87),(R Z7663 u46 46),(R Z4234 u87 87),(R Z4234 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4306,Z7770,(R u65 Z26 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5362,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u103 Z2024 103),Z6038,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2922 57),Z6976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z258,(R Z4638 u124 124),Z258,Z258⟩,⟨(R u121 Z1280 121),(R Z5487 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6338,Z2234,Z2234⟩,⟨(R u128 Z3245 128),(R Z7132 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z551 4),Z5106,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1517 14),Z5672,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u103 Z2429 103),Z6678,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5220 u87 87) u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1831 4),Z5806,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6834,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3859,Z7465,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4349 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u103 Z2065 103),Z6114,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2943 121),(R Z7031 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1335 u94 94),Z5523,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2261,Z6450,Z2261,Z2261⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z589 68),(R Z5151 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),Z5697,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6739,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3710,(R Z7349 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5269 u87 87) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1891 53),(R Z5829 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),Z6875,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3883,(R Z7526 u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4510,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R Z5419 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u106 106),(R Z6194 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3015 57),Z7068,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4725 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5554,Z1364,Z1364⟩,⟨Z2322,(R Z6518 u46 46),Z2322,Z2322⟩,⟨Z3495,Z7218,Z3495,Z3495⟩⟩,⟨⟨(R u14 Z653 14),Z5172,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1692 65),(R Z5763 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2497 128),Z6768,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3739,(R Z7392 u46 46),Z3739,Z3739⟩⟩,⟨⟨Z899,(R Z5291 u87 87),Z899,Z899⟩,⟨(R Z1948 u46 46),Z5855,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6908,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,⟨(R (R Z4194 u87 87) u91 91),(R Z7601 u46 46),(R (R Z4194 u87 87) u91 91),(R (R Z4194 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4600,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R (R Z5465 u91 91) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7097 u94 94),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z5080,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1471,(R Z5574 u124 124),Z1471,Z1471⟩,⟨(R (R Z2397 u78 78) u106 106),Z6602,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3572,Z7260,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z708 15),(R Z5196 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1763 u106 106),(R (R Z5786 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2608 u116 116),(R Z6796 u94 94),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3801,(R Z7434 u94 94),Z3801,Z3801⟩⟩,⟨⟨Z947,(R Z5313 u91 91),Z947,Z947⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R Z2805 u120 120),(R Z6928 u46 46),(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨(R Z4252 u87 87),(R Z7688 u94 94),(R Z4252 u87 87),(R Z4252 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4312,(R Z7787 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5376 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2028 103),Z6054,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u57 Z2929 57) u58 58),Z6986,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R Z276 u78 78),Z4652,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1299,(R Z5492 u91 91),Z1299,Z1299⟩,⟨Z2238,(R Z6362 u94 94),Z2238,Z2238⟩,⟨(R u128 Z3293 128),Z7142,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5112 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1522 u32 32),(R Z5677 u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u103 Z2438 103),Z6718,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3644,(R Z7303 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z729 15),(R Z5227 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5814 u124 124),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R (R Z6844 u46 46) u94 94),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3866,(R Z7479 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4368 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R Z5400 u124 124),Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R Z6129 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),Z7044,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4690,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1339 u94 94),(R Z5529 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6462,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z599,Z5157,Z599,Z599⟩,⟨(R u96 Z1640 96),(R Z5705 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2484,Z6745,Z2484,Z2484⟩,⟨Z3716,(R Z7357 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R Z5836 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6888,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨(R Z4122 u87 87),(R Z7535 u46 46),(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4564 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1128 u94 94),(R Z5425 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6213,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7072 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1396,Z5559,Z1396,Z1396⟩,⟨Z2334,(R Z6542 u94 94),Z2334,Z2334⟩,⟨Z3527,Z7229,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z658 14),Z5178,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1712,(R Z5768 u106 106),Z1712,Z1712⟩,⟨Z2502,Z6774,Z2502,Z2502⟩,⟨Z3759,Z7412,Z3759,Z3759⟩⟩,⟨⟨Z911,(R Z5296 u87 87),Z911,Z911⟩,⟨Z1955,Z5862,Z1955,Z1955⟩,⟨(R u53 Z2758 53),Z6912,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z4213 u87 87) u106 106),(R Z7633 u94 94),(R (R Z4213 u87 87) u106 106),(R (R Z4213 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4609 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1235,Z1235⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨(R u128 Z3196 128),Z7109,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5087,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1487,Z5579,Z1487,Z1487⟩,⟨Z2401,(R Z6614 u46 46),Z2401,Z2401⟩,⟨Z3581,Z7275,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z712 15),(R Z5202 u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1788 u39 39),Z5790,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2613,(R Z6808 u94 94),Z2613,Z2613⟩,⟨Z3826,(R Z7440 u46 46),Z3826,Z3826⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5324 u91 91) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u103 Z2008 103),(R Z5990 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2817 53),Z6935,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z4278,Z7720,Z4278,Z4278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4291,(R (R Z7744 u46 46) u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z5337 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2014 103),Z6009,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6940,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4617,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R (R Z5478 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R Z3233 u64 64),(R Z7118 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z523,(R Z5095 u91 91),Z523,Z523⟩,⟨Z1499,(R Z5663 u106 106),Z1499,Z1499⟩,⟨(R u15 Z2408 15),Z6653,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3591,Z7284,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5210 u87 87) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,Z5797,Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z6820,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3832,(R Z7448 u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4334 u91 91),(R Z7833 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5383,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u56 Z2046 56),Z6078,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2934 121),Z7003,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4663 u124 124),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1311 u58 58),(R Z5498 u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2243,Z6402,Z2243,Z2243⟩,⟨Z3317,(R Z7167 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),Z5131,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1567 15),Z5686,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3674,(R Z7333 u94 94),Z3674,Z3674⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5234 u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1859 68),(R Z5820 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6858,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3876,Z7503,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4476 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5407,Z1101,Z1101⟩,⟨(R u57 Z2100 57),Z6149,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3002 57),Z7056,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4702,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R Z5545 u106 106),Z1346,Z1346⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6493 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3452,Z7194,Z3452,Z3452⟩⟩,⟨⟨Z644,Z5163,Z644,Z644⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5755 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2490 128),(R Z6754 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3729,(R Z7366 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z885,(R (R Z5282 u87 87) u124 124),Z885,Z885⟩,⟨(R u117 Z1917 117),Z5842,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6898,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z4166,(R Z7574 u46 46),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4584 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z5444 u91 91) u106 106),Z1151,Z1151⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7079,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5066 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),Z5565,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,(R (R Z6554 u46 46) u94 94),Z2346,Z2346⟩,⟨Z3536,Z7242,Z3536,Z3536⟩⟩,⟨⟨(R u14 Z669 14),Z5185,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1736,(R Z5774 u106 106),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3775,Z7423,Z3775,Z3775⟩⟩,⟨⟨Z917,(R Z5302 u87 87),Z917,Z917⟩,⟨Z1965,Z5895,Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6920,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4228 u87 87),(R Z7649 u94 94),(R Z4228 u87 87),(R Z4228 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4302 u124 124),(R (R Z7759 u46 46) u94 94),(R u65 Z23 65)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5354,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u103 Z2021 103),Z6018,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6967 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u14 Z242 14),Z4624,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u121 Z1270 121),(R Z5482 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,⟨Z3237,(R Z7128 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5100 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u14 Z1508 14),(R (R Z5669 u106 106) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2417 15),(R Z6673 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5215 u87 87) u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1822 4),Z5802,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u52 Z2668 52),Z6826,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3840,Z7456,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4345 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),Z5390,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2057 103),Z6102,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4672,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R (R Z5507 u91 91) u124 124),Z1317,Z1317⟩,⟨Z2256,Z6422,Z2256,Z2256⟩,⟨Z3333,(R Z7178 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z583 68),(R Z5148 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,Z5692,Z1571,Z1571⟩,⟨Z2472,Z6736,Z2472,Z2472⟩,⟨Z3696,(R Z7339 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5255 u87 87) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 Z1879 53),(R Z5825 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R Z6870 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3880,Z7516,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4496,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,(R Z5415 u124 124),Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),Z7062,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4721 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1355,Z5551,Z1355,Z1355⟩,⟨(R Z2319 u46 46),Z6513,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3467,(R Z7198 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5169 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5760 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2494 128),Z6761,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3735,Z7385,Z3735,Z3735⟩⟩,⟨⟨Z891,(R Z5287 u87 87),Z891,Z891⟩,⟨Z1937,(R Z5850 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6905,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z4182,(R Z7588 u94 94),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4593,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u56 Z1186 56),(R (R Z5451 u91 91) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2204,(R Z6254 u94 94),Z2204,Z2204⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7087,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z440,Z5074,Z440,Z440⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2382,Z6582,Z2382,Z2382⟩,⟨Z3564,(R (R Z7253 u46 46) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5192,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1760 u106 106),(R (R Z5780 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2576 52),Z6788,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3784,Z7429,Z3784,Z3784⟩⟩,⟨⟨Z938,(R (R Z5310 u87 87) u124 124),Z938,Z938⟩,⟨Z1971,Z5962,Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z6925,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R (R Z4242 u87 87) u124 124),(R Z7674 u46 46),(R (R Z4242 u87 87) u124 124),(R (R Z4242 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4309,Z7773,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5373 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2025 103),Z6042,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2926 57),(R Z6978 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z264,Z4646,Z264,Z264⟩,⟨(R Z1282 u91 91),(R Z5488 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R u128 Z3246 128),(R (R Z7133 u46 46) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z554 4),Z5107,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,Z5673,Z1518,Z1518⟩,⟨Z2430,(R Z6690 u46 46),Z2430,Z2430⟩,⟨Z3633,Z7300,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5221 u87 87) u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5808 u124 124),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6839 u94 94),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3860,Z7474,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4358 u91 91) u124 124),Z88,Z88⟩,⟨Z1082,Z5396,Z1082,Z1082⟩,⟨(R Z2082 u120 120),Z6118,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),Z7038,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4681 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1336 u94 94),Z5525,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2264,(R Z6453 u94 94),Z2264,Z2264⟩,⟨Z3352,Z7182,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z590 68),(R Z5152 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5699 u124 124),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6740,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3712,Z7350,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5270 u87 87) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5830,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2737 117),(R Z6878 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3884,(R (R Z7527 u46 46) u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4554 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5421 u91 91) u106 106),Z1125,Z1125⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨(R u121 Z3036 121),Z7069,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,(R Z4726 u124 124),Z387,Z387⟩,⟨Z1366,(R Z5556 u124 124),Z1366,Z1366⟩,⟨Z2325,Z6522,Z2325,Z2325⟩,⟨Z3496,Z7220,Z3496,Z3496⟩⟩,⟨⟨(R u14 Z654 14),(R Z5175 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1694 65),(R (R Z5765 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z6769 u94 94),Z2498,Z2498⟩,⟨Z3741,Z7400,Z3741,Z3741⟩⟩,⟨⟨Z901,(R Z5292 u87 87),Z901,Z901⟩,⟨(R Z1949 u46 46),Z5856,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6909,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨(R Z4198 u87 87),Z7602,(R Z4198 u87 87),(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4601,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1219 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2213,Z6273,Z2213,Z2213⟩,⟨(R (R Z3180 u58 58) u64 64),Z7098,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z464,Z5081,Z464,Z464⟩,⟨Z1472,Z5575,Z1472,Z1472⟩,⟨(R Z2398 u78 78),Z6606,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3574,(R Z7261 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5198 u87 87) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1764 u106 106),(R (R Z5787 u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2609 u116 116),Z6797,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3803,Z7436,Z3803,Z3803⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5317 u91 91) u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨Z2806,Z6929,Z2806,Z2806⟩,⟨(R Z4254 u91 91),(R Z7691 u94 94),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4314 u91 91),Z7788,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5377 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2029 103),Z6058,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2930 121),Z6989,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4653,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1300,(R Z5493 u91 91),Z1300,Z1300⟩,⟨Z2239,Z6366,Z2239,Z2239⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7158,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z561 4),Z5113,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨Z2439,Z6722,Z2439,Z2439⟩,⟨Z3647,Z7304,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z730 15),(R Z5228 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1848 68),(R Z5815 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2690 52),(R Z6845 u94 94),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3868,Z7480,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4398,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5401,Z1093,Z1093⟩,⟨(R u57 Z2091 57),(R Z6130 u94 94),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2981 121),Z7047,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4692,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1340 u94 94),Z5531,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2290 u106 106),Z6466,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5158,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5706 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2485,Z6748,Z2485,Z2485⟩,⟨Z3718,(R (R Z7358 u46 46) u94 94),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5275 u87 87) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5837,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2741 117),(R Z6891 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z4126,(R Z7553 u46 46),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4569 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5426 u91 91),Z1134,Z1134⟩,⟨(R (R Z2159 u46 46) u58 58),Z6214,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u52 Z3072 52),Z7073,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4732,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1397,Z5560,Z1397,Z1397⟩,⟨Z2336,(R Z6546 u94 94),Z2336,Z2336⟩,⟨Z3530,(R Z7234 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z660 14),(R Z5180 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1717,(R Z5769 u106 106),Z1717,Z1717⟩,⟨Z2507,(R Z6775 u46 46),Z2507,Z2507⟩,⟨Z3760,(R Z7413 u94 94),Z3760,Z3760⟩⟩,⟨⟨Z913,(R Z5297 u87 87),Z913,Z913⟩,⟨Z1959,(R Z5866 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z6913 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R (R Z4214 u87 87) u106 106),(R Z7643 u94 94),(R (R Z4214 u87 87) u106 106),(R (R Z4214 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4610 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R (R Z5472 u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨(R u128 Z3198 128),Z7112,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5088 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1495 u94 94),Z5580,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,Z6618,Z2402,Z2402⟩,⟨Z3583,Z7278,Z3583,Z3583⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5205 u87 87) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1789,(R Z5793 u124 124),Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z6809,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3827,Z7441,Z3827,Z3827⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5326 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u103 Z2010 103),Z5994,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2819 53),(R Z6936 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z4282,Z7724,Z4282,Z4282⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4293,(R Z7754 u94 94),(R u65 Z20 65)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5338,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u103 Z2016 103),Z6010,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6941,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z225,Z4618,Z225,Z225⟩,⟨(R u57 Z1253 57),(R Z5479 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R Z3234 u64 64),Z7119,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5096 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1505,(R Z5665 u106 106),Z1505,Z1505⟩,⟨(R u15 Z2411 15),Z6654,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3593,(R Z7287 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1808 103),(R Z5799 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2663 u116 116),Z6823,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3833,(R (R Z7449 u46 46) u94 94),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4338 u91 91),Z7834,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5387 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2047 56),Z6082,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2936 121),Z7004,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4664 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1312 u58 58),(R (R Z5500 u91 91) u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2245,Z6406,Z2245,Z2245⟩,⟨Z3319,Z7173,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z577 68),Z5132,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z5687,Z1568,Z1568⟩,⟨Z2459,Z6733,Z2459,Z2459⟩,⟨Z3675,Z7334,Z3675,Z3675⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5248 u87 87) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1862 68),Z5821,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R Z6859 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3877,(R Z7508 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4480,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1105,(R Z5409 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z6150,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3003 57),Z7057,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4704,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5546 u106 106),Z1347,Z1347⟩,⟨Z2295,(R Z6494 u94 94),Z2295,Z2295⟩,⟨Z3456,Z7195,Z3456,Z3456⟩⟩,⟨⟨Z645,Z5164,Z645,Z645⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5756 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2491,Z6755,Z2491,Z2491⟩,⟨Z3730,Z7367,Z3730,Z3730⟩⟩,⟨⟨Z887,(R Z5283 u87 87),Z887,Z887⟩,⟨Z1924,(R Z5844 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6901,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z4169,Z7575,Z4169,Z4169⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4588 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R Z5445 u91 91),Z1153,Z1153⟩,⟨Z2194,Z6238,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7083,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5070 u87 87) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),Z5566,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,(R Z6558 u94 94),Z2347,Z2347⟩,⟨Z3540,Z7243,Z3540,Z3540⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z5186,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1741,(R (R Z5776 u106 106) u124 124),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6783 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3778,(R Z7424 u94 94),Z3778,Z3778⟩⟩,⟨⟨Z922,(R (R Z5304 u87 87) u124 124),Z922,Z922⟩,⟨Z1966,Z5934,Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R Z6922 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z4230 u87 87),(R Z7656 u46 46),(R Z4230 u87 87),(R Z4230 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4303 u124 124),(R Z7760 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5358,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2022 103),Z6030,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2920 57),Z6968,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z243 14),Z4629,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1271 121),(R Z5483 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R Z6333 u46 46),Z2232,Z2232⟩,⟨(R u128 Z3243 128),(R Z7129 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z546,(R Z5101 u91 91),Z546,Z546⟩,⟨Z1509,(R Z5670 u106 106),Z1509,Z1509⟩,⟨(R u15 Z2420 15),(R Z6674 u46 46),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3601,(R Z7297 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5216 u87 87) u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),(R Z5804 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6829 u94 94),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3854,(R Z7457 u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4346 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5391,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2058 103),Z6106,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2940 121),(R Z7023 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4673,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,(R Z5508 u91 91),Z1328,Z1328⟩,⟨Z2258,Z6430,Z2258,Z2258⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R Z5149 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),Z5693,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6737,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3707,Z7340,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),(R Z5257 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1881 53),Z5826,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2732 53),Z6871,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3881,(R Z7522 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4501 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,(R Z5416 u124 124),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R Z7064 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4722 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z6514,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5170,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),(R Z5761 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,Z6764,Z2495,Z2495⟩,⟨Z3737,(R Z7388 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z895,(R (R Z5289 u87 87) u124 124),Z895,Z895⟩,⟨(R Z1945 u46 46),(R Z5851 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),Z6906,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z4186,(R (R Z7593 u46 46) u94 94),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4594,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u56 Z1189 56),(R Z5453 u91 91),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2207,Z6262,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7089,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z447 14),(R Z5078 u106 106),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1469,Z5571,Z1469,Z1469⟩,⟨Z2388,(R Z6585 u46 46),Z2388,Z2388⟩,⟨Z3566,(R Z7254 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5193 u87 87) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1761,(R Z5781 u106 106),Z1761,Z1761⟩,⟨(R Z2585 u58 58),(R Z6789 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3789,(R Z7430 u46 46),Z3789,Z3789⟩⟩,⟨⟨Z940,(R (R Z5311 u87 87) u124 124),Z940,Z940⟩,⟨Z1972,Z5966,Z1972,Z1972⟩,⟨(R u117 Z2788 117),Z6926,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z4246 u87 87),(R Z7678 u46 46),(R Z4246 u87 87),(R Z4246 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R Z7783 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5374 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2026 103),Z6046,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2927 57),Z6979,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z270,Z4647,Z270,Z270⟩,⟨Z1288,(R Z5489 u91 91),Z1288,Z1288⟩,⟨Z2236,Z6354,Z2236,Z2236⟩,⟨(R u128 Z3247 128),(R Z7134 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u4 Z555 4),Z5108,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1519 14),Z5674,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u103 Z2432 103),Z6714,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3639,Z7301,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5225 u87 87) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u4 Z1836 4),Z5809,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z6842 u94 94),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3861,(R Z7475 u46 46),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4359 u91 91) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z5397,Z1087,Z1087⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z7042,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4682 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1337 u94 94),Z5526,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2267,(R Z6454 u94 94),Z2267,Z2267⟩,⟨Z3353,(R Z7184 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5154 u106 106) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),Z5700,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,Z6742,Z2481,Z2481⟩,⟨Z3713,(R Z7353 u94 94),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5271 u87 87) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z5831,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6885,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3885,(R Z7528 u94 94),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4558 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1126 u94 94),(R Z5423 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z6206,Z2145,Z2145⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4727 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z5557,Z1367,Z1367⟩,⟨Z2328,(R Z6534 u94 94),Z2328,Z2328⟩,⟨Z3498,Z7224,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z655 14),Z5176,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u65 Z1700 65),(R Z5766 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2499 128),Z6770,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3756,(R Z7401 u94 94),Z3756,Z3756⟩⟩,⟨⟨Z905,(R Z5293 u87 87),Z905,Z905⟩,⟨(R Z1950 u46 46),(R Z5860 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6910,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨(R Z4206 u87 87),(R Z7623 u46 46),(R Z4206 u87 87),(R Z4206 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4602,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R (R Z5467 u91 91) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2214,Z6274,Z2214,Z2214⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),Z7107,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z5085 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,Z5576,Z1473,Z1473⟩,⟨(R (R Z2399 u78 78) u106 106),Z6609,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z710 15),(R Z5199 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1765,(R Z5788 u106 106),Z1765,Z1765⟩,⟨(R Z2610 u116 116),Z6800,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3806,Z7438,Z3806,Z3806⟩⟩,⟨⟨(R Z966 u87 87),(R Z5320 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1976,Z5982,Z1976,Z1976⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6933,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨Z4258,(R (R Z7693 u46 46) u94 94),Z4258,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4321 u91 91),(R Z7791 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5379 u106 106) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z6062 u94 94),Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R Z6992 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4656,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1302,(R Z5494 u91 91),Z1302,Z1302⟩,⟨Z2240,Z6370,Z2240,Z2240⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7159 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z563 4),Z5114,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,Z5679,Z1564,Z1564⟩,⟨(R u103 Z2441 103),Z6725,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3649,(R Z7310 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z731 15),(R Z5229 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1851 68),Z5816,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z6850,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3873,(R Z7483 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4410 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z5402,Z1098,Z1098⟩,⟨(R u57 Z2093 57),Z6138,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2999,Z7048,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),(R Z4697 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1342,(R Z5542 u106 106),Z1342,Z1342⟩,⟨(R (R Z2291 u106 106) u124 124),Z6470,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5159,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5707,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2486 128),Z6749,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3719,(R Z7359 u94 94),Z3719,Z3719⟩⟩,⟨⟨Z864,(R (R Z5276 u87 87) u106 106),Z864,Z864⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5838,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2742 117),Z6892,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R Z4130 u91 91),Z7554,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4571 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z5428 u91 91) u124 124),Z1135,Z1135⟩,⟨(R Z2160 u58 58),(R Z6218 u46 46),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7076,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5057 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,Z5561,Z1398,Z1398⟩,⟨Z2342,(R Z6549 u94 94),Z2342,Z2342⟩,⟨Z3531,Z7235,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z663 14),Z5181,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1729,(R (R Z5771 u106 106) u124 124),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6776,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3761,Z7414,Z3761,Z3761⟩⟩,⟨⟨Z914,(R Z5298 u87 87),Z914,Z914⟩,⟨Z1961,(R Z5867 u124 124),Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z6914,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4218 u87 87),(R Z7644 u94 94),(R Z4218 u87 87),(R Z4218 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4612 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5473 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6302,Z2220,Z2220⟩,⟨(R Z3209 u94 94),Z7113,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z493,(R (R Z5092 u91 91) u106 106),Z493,Z493⟩,⟨(R Z1496 u94 94),(R Z5584 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2404,Z6634,Z2404,Z2404⟩,⟨Z3585,(R Z7279 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z714 15),(R Z5206 u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z1796 103),Z5794,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,Z6813,Z2639,Z2639⟩,⟨Z3829,(R Z7444 u94 94),Z3829,Z3829⟩⟩,⟨⟨Z970,Z5332,Z970,Z970⟩,⟨(R u103 Z2011 103),Z5998,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2821 53),Z6937,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z4286,(R Z7735 u94 94),Z4286,Z4286⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32528 ok32528)
