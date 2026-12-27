import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138547391594550) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 1022424877082640398) (lf 12416589993) (lf 12416589993)) (node (lf 14832771213) (lf 990910677626060856) (lf 14832771213) (lf 14832771213)) (lf 8523800663)) (node (node (lf 10403029131) (lf 12080513076) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 1022435875957178438) (lf 7583703085) (lf 7583703085)) (lf 121510330785941) (lf 3244303)) (node (node (lf 10182836929063844724740) (lf 16912449648) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 1153024868229808142) (lf 32439015923739) (lf 32439015923739)) (lf 69825498701911) (lf 3260753)) (node (node (lf 17044242358287) (lf 113257214492726) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 999920073890840602) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 10604306462))) (node (node (node (lf 1335431) (lf 117656670437462) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1022431474689376278) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 8191327249606954909756) (lf 52232104501263) (lf 52232104501263)) (lf 14020088513050675347516)) (node (node (lf 774698310208405636) (lf 117660227125306) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 8191020978444014092300) (lf 12550824099) (lf 12550824099)) (lf 52232641372183) (lf 3195163)) (node (node (lf 118208171548823) (lf 7822347315643144585246) (lf 118208171548823) (lf 118208171548823)) (node (lf 846779546229620890) (lf 990882087907393556) (lf 846779546229620890) (lf 846779546229620890)) (lf 140202699579551) (lf 3490139)) (node (node (lf 999903581552459918) (lf 1144016568390123578) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 56630687948871) (lf 140752253648932) (lf 56630687948871) (lf 56630687948871)) (lf 8389501029) (lf 14362402902))) (node (node (node (lf 1613957) (lf 113260301500446) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 1022418281623388198) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 1153043563148984382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 14093884496544365527102)) (node (node (lf 139279) (lf 139651802185806) (lf 139279) (lf 139279)) (node (lf 101716973740181) (lf 1153035863212032012) (lf 101716973740181) (lf 101716973740181)) (lf 972895731106496662) (lf 3375405)) (node (node (lf 5973155865) (lf 9371981904228622581790) (lf 5973155865) (lf 5973155865)) (node (lf 139100905971885) (lf 1153040261795479572) (lf 139100905971885) (lf 139100905971885)) (lf 1859779) (lf 3391851)) (node (node (lf 1351717) (lf 1144027563506401358) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 7969840213335401267248) (lf 5973286981) (lf 5973286981)) (lf 17114718439) (lf 16912523388))) (node (node (node (lf 1187973) (lf 11543461932) (lf 1187973) (lf 1187973)) (node (lf 16040468623) (lf 1022425979412856888) (lf 16040468623) (lf 16040468623)) (lf 6107603027) (lf 3514795)) (node (node (lf 1204243) (lf 15301640282) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7010456380421731205134) (lf 31339772698647) (lf 31339772698647)) (lf 14564368537) (lf 3522875)) (node (node (lf 86871821664394) (lf 837768493180338228) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819325087) (lf 1153024868766679062) (lf 12819325087) (lf 12819325087)) (lf 1892521) (lf 3219847)) (node (node (lf 15503515811) (lf 1144039658134208608) (lf 15503515811) (lf 15503515811)) (node (lf 6107521091) (lf 7010609525898806263864) (lf 6107521091) (lf 6107521091)) (lf 974899) (lf 1135001673023848492)))) (node (node (node (node (lf 155659) (lf 102263507599418) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1022407285298987028) (lf 3959791659) (lf 3959791659)) (node (lf 15906414733) (lf 1153043562746331192) (lf 15906414733) (lf 15906414733)) (lf 7986667575)) (node (node (lf 11476787339) (lf 13825065014) (lf 11476787339) (lf 11476787339)) (node (lf 97318323159184) (lf 124809335406672) (lf 97318323159184) (lf 97318323159184)) (lf 121510330671253) (lf 3195157)) (node (node (lf 117110136316053) (lf 9297933719155262193694) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 1153030365788028942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 69825498701855) (lf 3408215)) (node (node (lf 105014032031895) (lf 7516930102) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161633475) (lf 990888686051000356) (lf 14161633475) (lf 14161633475)) (lf 1941675) (lf 12080685108))) (node (node (node (lf 1335443) (lf 8926396506) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1022413882771505178) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945543) (lf 7674728344649111994430) (lf 122609573945543) (lf 122609573945543)) (lf 141304224653533)) (node (node (lf 9961593089371192508422) (lf 126456320278586) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661834773) (lf 1153011673955860492) (lf 33538661834773) (lf 33538661834773)) (lf 122610110882003) (lf 3211553)) (node (node (lf 963853893275631750) (lf 9298113863140357341214) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 1153022669609173012) (lf 4094124077) (lf 4094124077)) (lf 139652943757470) (lf 3408225)) (node (node (lf 794641) (lf 963883575995449422) (lf 794641) (lf 794641)) (node (lf 127008023044291) (lf 7969840207837843128358) (lf 127008023044291) (lf 127008023044291)) (lf 1941733) (lf 786439))) (node (node (node (lf 581639) (lf 10603986974) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 140752723427366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 140752253927494) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141304358756543)) (node (node (lf 3288473613) (lf 125358553464916) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1153043559793541132) (lf 103916265447589) (lf 103916265447589)) (lf 53332287348821) (lf 3424565)) (node (node (lf 12416393365) (lf 810742497369554988) (lf 12416393365) (lf 12416393365)) (node (lf 138551150149804) (lf 6493947550754970746902) (lf 138551150149804) (lf 138551150149804)) (lf 13134604257418382426180) (lf 3408241)) (node (node (lf 125905692565667) (lf 1144030862041284692) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 7969849220534656024624) (lf 14564270279) (lf 14564270279)) (lf 2089199) (lf 17046741118))) (node (node (node (lf 1253521) (lf 11543642156) (lf 1253521) (lf 1253521)) (node (lf 12819161231) (lf 140752723574840) (lf 12819161231) (lf 12819161231)) (lf 14295916691) (lf 3211529)) (node (node (lf 5570256915) (lf 17046683738) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 8191093037137563779086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12765696389844703002650) (lf 3522881)) (node (node (lf 837756402512576650) (lf 954862083492184116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 1153025968278323222) (lf 139650796044446) (lf 139650796044446)) (lf 909421) (lf 3441021)) (node (node (lf 3288670247) (lf 1144052852273938528) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 8191201146618365050936) (lf 1663115) (lf 1663115)) (lf 111830139851395718072385586) (lf 963869285229969460)))) (node (node (node (node (lf 548883) (lf 1135009369605242938) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 1022424877485293588) (lf 11611234467) (lf 11611234467)) (node (lf 1062963874826322060) (lf 1153025970828460092) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1777849)) (node (node (lf 7453250302387237781643) (lf 786486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 999917871176597592) (lf 3959873587) (lf 3959873587)) (lf 990909030104334484) (lf 3326229)) (node (node (lf 954862087049461892) (lf 810734801861902366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559963) (lf 999920073085534222) (lf 105016045559963) (lf 105016045559963)) (lf 69825364451407) (lf 3211609)) (node (node (lf 122608365592731) (lf 139646433361974) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953868501719538221060) (lf 7674674287159932289060) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1859787) (lf 1105974))) (node (node (node (lf 1089541) (lf 139646433230855) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1022435873004388378) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945487) (lf 990906279982137406) (lf 122609573945487) (lf 122609573945487)) (lf 140754468831452)) (node (node (lf 13892722831) (lf 116562057658446) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 8191183108030599725068) (lf 33538661720085) (lf 33538661720085)) (lf 122610110881943) (lf 3195173)) (node (node (lf 204823) (lf 9371909846634584522782) (lf 204823) (lf 204823)) (node (lf 68723570860077) (lf 8191201126827155750932) (lf 68723570860077) (lf 68723570860077)) (lf 6510288977) (lf 3391845)) (node (node (lf 2885984291) (lf 113256140849230) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 6936804530807277813808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941677) (lf 15301640199))) (node (node (node (lf 1630343) (lf 138549069316126) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1022431476434206768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 999920077514719312) (lf 62128917192783) (lf 62128917192783)) (lf 140754602934462)) (node (node (lf 5436219409) (lf 14362034262) (lf 5436219409) (lf 5436219409)) (node (lf 846777897163571364) (lf 6493929531958414721038) (lf 846777897163571364) (lf 846777897163571364)) (lf 12691760790363645214744) (lf 3424567)) (node (node (lf 50031738740763) (lf 837764096207568940) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 8191048005539336503318) (lf 8523341883) (lf 8523341883)) (lf 1062975421309026468) (lf 3506545)) (node (node (lf 6641602578041397330052) (lf 117655261151318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 1153029268558086192) (lf 1646789) (lf 1646789)) (lf 13577312605488510795824) (lf 810742499852582956))) (node (node (node (lf 1646745) (lf 102266661453876) (lf 1646745) (lf 1646745)) (node (lf 1071961176731369638) (lf 1022431477239513148) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1744981) (lf 3326217)) (node (node (lf 14161191059) (lf 16912449632) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 7674638246268285353998) (lf 3825655861) (lf 3825655861)) (lf 16980353237) (lf 3342661)) (node (node (lf 4228112411) (lf 1035926877187604532) (lf 4228112411) (lf 4228112411)) (node (lf 516153) (lf 1153043560464629782) (lf 516153) (lf 516153)) (lf 909411) (lf 3359103)) (node (node (lf 3825606697) (lf 1022413881831981068) (lf 3825606697) (lf 3825606697)) (node (lf 14832771275) (lf 8191210153817619808312) (lf 14832771275) (lf 14832771275)) (lf 15168323762) (lf 98964972896308)))) (node (node (node (node (lf 1335429) (lf 113258758275150) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 140752723279892) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 990906279847919676) (lf 1695823) (lf 1695823)) (lf 1007707)) (node (node (lf 1206988890464952324) (lf 16912449590) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3959840787) (lf 140752723886174) (lf 3959840787) (lf 3959840787)) (lf 52232775721031) (lf 3277079)) (node (node (lf 84022336846697872777953286) (lf 7600896314765679738910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 6789140490831622602772) (lf 105015911276699) (lf 105015911276699)) (lf 69825364418591) (lf 3359067)) (node (node (lf 122608365592719) (lf 102262098313274) (lf 122608365592719) (lf 122608365592719)) (node (lf 14295834821) (lf 1153024869706203172) (lf 14295834821) (lf 14295834821)) (lf 1941613) (lf 13825531982))) (node (node (node (lf 565253) (lf 94568603549726) (lf 565253) (lf 565253)) (node (lf 103915460059277) (lf 1022424878559035428) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491847) (lf 8191327250706466537534) (lf 131406606491847) (lf 131406606491847)) (lf 2089087)) (node (node (lf 13892837519) (lf 125358150811726) (lf 13892837519) (lf 13892837519)) (node (lf 93091568007182266614972436) (lf 1153024868095590412) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 118211661586583) (lf 3162407)) (node (node (lf 3825410069) (lf 1144001175227154462) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 8191210134026410508308) (lf 68723570810925) (lf 68723570810925)) (lf 843875) (lf 3408231)) (node (node (lf 12013838499) (lf 1135020364117311566) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 8191183127821809025072) (lf 4899528773) (lf 4899528773)) (lf 7584211023) (lf 917509))) (node (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (node (lf 12819243175) (lf 140752723509296) (lf 12819243175) (lf 12819243175)) (node (lf 14027448465) (lf 140752254074968) (lf 14027448465) (lf 14027448465)) (lf 17249059068)) (node (node (lf 11879456909) (lf 14362214486) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163456660) (lf 8191029986742780477454) (lf 846777897163456660) (lf 846777897163456660)) (lf 119311441764505) (lf 3391803)) (node (node (lf 10404369013426501148682) (lf 1135001672419639340) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638576148511) (lf 1153018271696814102) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 3539315)) (node (node (lf 8412526040113757855876) (lf 138546787385434) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1153040263674527792) (lf 1663051) (lf 1663051)) (lf 958547) (lf 94566926204972))) (node (node (node (lf 1812045835) (lf 12080332852) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176328683662) (lf 1022431477373730878) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 12544308434414017740820) (lf 3260685)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 7010609502809062080526) (lf 12416622761) (lf 12416622761)) (lf 53332690034767) (lf 3408207)) (node (node (lf 6375596055) (lf 1035926877858742324) (lf 6375596055) (lf 6375596055)) (node (lf 466993) (lf 1153024869035114522) (lf 466993) (lf 466993)) (lf 811083) (lf 3473791)) (node (node (lf 1384615) (lf 1022435872064864268) (lf 1384615) (lf 1384615)) (node (lf 14832722061) (lf 7969930289725995352120) (lf 14832722061) (lf 14832722061)) (lf 7852564565) (lf 117656670355510))))) (node (node (node (node (node (lf 90119) (lf 927843786745823290) (lf 90119) (lf 90119)) (node (lf 1450153) (lf 1022431474152505358) (lf 1450153) (lf 1450153)) (node (lf 15906513037) (lf 8191327247407931654200) (lf 15906513037) (lf 15906513037)) (lf 8523800631)) (node (node (lf 11476770955) (lf 138550545711156) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 124809335324742) (lf 7583703081) (lf 7583703081)) (lf 121510599237829) (lf 3260687)) (node (node (lf 10182981044251920580612) (lf 17046683760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 990896381156114446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332690001951) (lf 3342673)) (node (node (lf 34636696870935) (lf 116555749425206) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161584323) (lf 140752253567002) (lf 14161584323) (lf 14161584323)) (lf 1958125) (lf 11543085061))) (node (node (node (lf 1204363) (lf 117656670568534) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 1022435872735952918) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 1153040264479834172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1711436586065756220)) (node (node (lf 1171471) (lf 12482986042) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1153002877862707212) (lf 12550824083) (lf 12550824083)) (lf 103367511432038939215151174) (lf 3244315)) (node (node (lf 118208171532435) (lf 927828392173748254) (lf 118208171532435) (lf 118208171532435)) (node (lf 855786745484361882) (lf 1153018271562596372) (lf 855786745484361882) (lf 855786745484361882)) (lf 140202699514015) (lf 3539291)) (node (node (lf 999903581552427150) (lf 9372080998813587701818) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98530627489893313900199942) (lf 1153043561404153892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693613) (lf 1089626))) (node (node (node (lf 122887) (lf 116558836432926) (lf 122887) (lf 122887)) (node (lf 130304812916909) (lf 1022420480646676518) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 1153030369411907652) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 115457101795695841518534718)) (node (node (lf 3288473615) (lf 117661971955796) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 990910674673270796) (lf 103915996995749) (lf 103915996995749)) (lf 999917878962077846) (lf 3391789)) (node (node (lf 10268893333) (lf 1134993975838375966) (lf 10268893333) (lf 10268893333)) (node (lf 103916332548268) (lf 999920073488187412) (lf 103916332548268) (lf 103916332548268)) (lf 1859747) (lf 3457387)) (node (node (lf 55528894341157) (lf 116555749474388) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 990895283926171696) (lf 5973352521) (lf 5973352521)) (lf 16040911055) (lf 16912449543))) (node (node (node (lf 1253509) (lf 11543511084) (lf 1253509) (lf 1253509)) (node (lf 12819194023) (lf 1022431476971077688) (lf 12819194023) (lf 12819194023)) (lf 6107619411) (lf 3547567)) (node (node (lf 1543675923) (lf 15435874394) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 990876589946519566) (lf 30239992635415) (lf 30239992635415)) (lf 977398781112287384) (lf 3350935)) (node (node (lf 102265185853586) (lf 837768494254080052) (lf 102265185853586) (lf 102265185853586)) (node (lf 17114325179) (lf 7674701301061115166742) (lf 17114325179) (lf 17114325179)) (lf 1876169) (lf 3375485)) (node (node (lf 1035920284480454790) (lf 1144040757645852768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521035) (lf 7674692312553558081592) (lf 6107521035) (lf 6107521035)) (lf 811091) (lf 837768495663366196)))) (node (node (node (node (lf 286731) (lf 102263507648570) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 1022413882368851988) (lf 3959775267) (lf 3959775267)) (node (lf 15906611341) (lf 7969849227131725791292) (lf 15906611341) (lf 15906611341)) (lf 2105561)) (node (node (lf 13624270987) (lf 14227767350) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1022439175163199568) (lf 1466419) (lf 1466419)) (lf 990910679573217476) (lf 3227925)) (node (node (lf 810731505810817156) (lf 6862999530218191224862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 990906276760911886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 52232909938767) (lf 3424599)) (node (node (lf 122606218076311) (lf 7516979254) (lf 122606218076311) (lf 122606218076311)) (node (lf 8338874188302428700867) (lf 1153018272636338212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958115) (lf 12080021511))) (node (node (node (lf 1597587) (lf 138547391594586) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1022420479841370138) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 7674737351848366751806) (lf 131405666967751) (lf 131405666967751)) (lf 141304224653501)) (node (node (lf 9961593097067841052678) (lf 12483166266) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 33538930286629) (lf 7674638245168773726220) (lf 33538930286629) (lf 33538930286629)) (lf 119311441748167) (lf 3244321)) (node (node (lf 963857191877664902) (lf 963857187716382750) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107771) (lf 7010609506107596963860) (lf 8389107771) (lf 8389107771)) (lf 139652943691934) (lf 3473761)) (node (node (lf 1297089471254298640) (lf 963883576398102606) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 127008023109831) (lf 1153024869840420902) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909) (lf 1106016))) (node (node (node (lf 1171591) (lf 125354929586206) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 1022418282294476848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1153043563685855302) (lf 1712209) (lf 1712209)) (lf 140203773386943)) (node (node (lf 5435957261) (lf 14227996756) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 8191020979543525720078) (lf 103916265447573) (lf 103916265447573)) (lf 53332287348809) (lf 3473717)) (node (node (lf 14563877013) (lf 810742498443296812) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 6789095455934860443670) (lf 1564735) (lf 1564735)) (lf 13134604257418382426148) (lf 3441009)) (node (node (lf 125906229436579) (lf 117654187360342) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 990896383437815856) (lf 1646791) (lf 1646791)) (lf 1958095) (lf 17046683655))) (node (node (node (lf 1384593) (lf 138550008840236) (lf 1384593) (lf 1384593)) (node (lf 16040386703) (lf 1022421581634715708) (lf 16040386703) (lf 16040386703)) (lf 14430134467) (lf 3227913)) (node (node (lf 10134659219) (lf 15301640288) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 6494001589552452780046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12765696389844702937114) (lf 3547567)) (node (node (lf 1302559) (lf 963869283820683316) (lf 1302559) (lf 1302559)) (node (lf 4228358201) (lf 1153035863883120662) (lf 4228358201) (lf 4228358201)) (lf 893027) (lf 3473789)) (node (node (lf 3825541159) (lf 1144052852273938544) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1153024871048380472) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 98964972716084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963883578881130574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1022431474555158548) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472298791052) (lf 1153029269363392572) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 17181638840)) (node (node (lf 1155085) (lf 15301640246) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 1022439175700070488) (lf 3691405347) (lf 3691405347)) (lf 990910679573102740) (lf 3162391)) (node (node (lf 954862087250813060) (lf 9297969747952281223198) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399648939) (lf 140752253468686) (lf 103916399648939) (lf 103916399648939)) (lf 52232909873183) (lf 3227993)) (node (node (lf 105014031999119) (lf 927843785336537146) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 7010609514903689986084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1859755) (lf 12483338298))) (node (node (node (lf 106501) (lf 125353251962980) (lf 106501) (lf 106501)) (node (lf 103915728511147) (lf 1022413883442593828) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 8191291221909447508030) (lf 131405666967695) (lf 131405666967695)) (lf 140754468831420)) (node (node (lf 10671480971) (lf 117661569302606) (lf 10671480971) (lf 10671480971)) (node (lf 64325524299797) (lf 1153022669072302092) (lf 64325524299797) (lf 64325524299797)) (lf 119311441649815) (lf 3227941)) (node (node (lf 3825410071) (lf 86867861782558) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 1153024868632461332) (lf 4094074925) (lf 4094074925)) (lf 1585320401457315920) (lf 3424613)) (node (node (lf 3422855203) (lf 113257214591054) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489772093574) (lf 7010591507102250238000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999) (lf 15301927012))) (node (node (node (lf 335879) (lf 139648580960286) (lf 335879) (lf 335879)) (node (lf 8707709976289488437388) (lf 1022435874480783408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 140752254009424) (lf 62128917192777) (lf 62128917192777)) (lf 1153061708313116862)) (node (node (lf 9731956877) (lf 14362083414) (lf 9731956877) (lf 9731956877)) (node (lf 846777897163571348) (lf 6789077437138304417806) (lf 846777897163571348) (lf 846777897163571348)) (lf 12691792317210438467608) (lf 3277113)) (node (node (lf 10404224882845061103626) (lf 927836088755142700) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309023) (lf 1153006177068728342) (lf 4228309023) (lf 4228309023)) (lf 13208400242012121219142) (lf 3359091)) (node (node (lf 8412490009117514285188) (lf 1144031961552781398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 8191246178216592326704) (lf 14564335817) (lf 14564335817)) (lf 1657386792661942320) (lf 94566925910060))) (node (node (node (lf 1646761) (lf 113261777895476) (lf 1646761) (lf 1646761)) (node (lf 1071953479747289230) (lf 1022435875286089788) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 46734814781461) (lf 3178765)) (node (node (lf 10403111059) (lf 17046683744) (lf 10403111059) (lf 10403111059)) (node (lf 3825655849) (lf 1153018271159943182) (lf 3825655849) (lf 3825655849)) (lf 16913244372) (lf 3162439)) (node (node (lf 6375596059) (lf 98963563479092) (lf 6375596059) (lf 6375596059)) (node (lf 516145) (lf 1153018271965249562) (lf 516145) (lf 516145)) (lf 1007727) (lf 3383707)) (node (node (lf 11342766245) (lf 1022420478901846028) (lf 11342766245) (lf 11342766245)) (node (lf 14027415693) (lf 1153025970560024632) (lf 14027415693) (lf 14027415693)) (lf 8389566565) (lf 1135006071070359604)))) (node (node (node (node (lf 1597573) (lf 116557158940756) (lf 1597573) (lf 1597573)) (node (lf 1400971) (lf 1022420479572934678) (lf 1400971) (lf 1400971)) (node (lf 52232238784583) (lf 8191291220809935880252) (lf 52232238784583) (lf 52232238784583)) (lf 1007675)) (node (node (lf 9731940491) (lf 17046683702) (lf 9731940491) (lf 9731940491)) (node (lf 12550840499) (lf 7674485122781442850828) (lf 12550840499) (lf 12550840499)) (lf 52232775720983) (lf 3293463)) (node (node (lf 84023517438318590189256710) (lf 837756398552432670) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221098) (lf 7010501419716539875348) (lf 855787295844221098) (lf 855787295844221098)) (lf 69825364353055) (lf 3391835)) (node (node (lf 855771350710796430) (lf 102262098362426) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369674949) (lf 990896382632509476) (lf 15369674949) (lf 15369674949)) (lf 7584194661) (lf 14228168788))) (node (node (node (lf 1155205) (lf 98966650126366) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 1022431475628900388) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439662223) (lf 1153040264614051902) (lf 122609439662223) (lf 122609439662223)) (lf 14093884496544902529118)) (node (node (lf 7600770206283894702214) (lf 126457662455886) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025196665124454420) (lf 990896381021896716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122609976533143) (lf 3227943)) (node (node (lf 5972893717) (lf 86868935573534) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 1153025968144105492) (lf 103916399665325) (lf 103916399665325)) (lf 811043) (lf 3424615)) (node (node (lf 12013854883) (lf 1144027563506270286) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1153022671488221232) (lf 5436416071) (lf 5436416071)) (lf 8523735143) (lf 1089648))) (node (node (node (lf 1253511) (lf 113261241024556) (lf 1253511) (lf 1253511)) (node (lf 16040468647) (lf 140749300523056) (lf 16040468647) (lf 16040468647)) (node (lf 114912791167120) (lf 1153043564893814872) (lf 114912791167120) (lf 114912791167120)) (lf 3162371)) (node (node (lf 14026940557) (lf 138552827412566) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796951) (lf 1153003977508569102) (lf 31339772796951) (lf 31339772796951)) (lf 14564384969) (lf 3440955)) (node (node (lf 102815008776339) (lf 1144008871808598060) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705591) (lf 1153022669743390742) (lf 69823216705591) (lf 69823216705591)) (lf 15503777959) (lf 3252619)) (node (node (lf 1368103) (lf 139646433230938) (lf 1368103) (lf 1368103)) (node (lf 5302214723) (lf 999920075367235632) (lf 5302214723) (lf 5302214723)) (lf 958515) (lf 1026915281966759980))) (node (node (node (lf 5033271307) (lf 12080382004) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 140752723623998) (lf 1450033) (lf 1450033)) (lf 121510599237843) (lf 3326221)) (node (node (lf 14161240211) (lf 15435956326) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 7674692289463813898254) (lf 12416622745) (lf 12416622745)) (lf 69825498701915) (lf 3440975)) (node (node (lf 4228112399) (lf 1135006070466281524) (lf 4228112399) (lf 4228112399)) (node (lf 1441185969646010416) (lf 8191210137324945391642) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 811051) (lf 3506559)) (node (node (lf 11879653541) (lf 140752723214348) (lf 11879653541) (lf 11879653541)) (node (lf 14832771269) (lf 990906279579484216) (lf 14832771269) (lf 14832771269)) (lf 7852564533) (lf 8926216246))))) (node (node (node (node (node (lf 286727) (lf 954865384510095418) (lf 286727) (lf 286727)) (node (lf 1515689) (lf 1022435872199081998) (lf 1515689) (lf 1515689)) (node (lf 15906611397) (lf 999920075904106552) (lf 15906611397) (lf 15906611397)) (lf 7986798679)) (node (node (lf 13624254603) (lf 139650057355316) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 1022439174492110918) (lf 11879686313) (lf 11879686313)) (lf 121510599237781) (lf 3326223)) (node (node (lf 83418980840614172431630340) (lf 139654889193596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 8191210130727875624974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825498701903) (lf 3424597)) (node (node (lf 52228882882575) (lf 117655261069366) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624729795) (lf 1153043560733065242) (lf 13624729795) (lf 13624729795)) (lf 1941731) (lf 11543814188))) (node (node (node (lf 1335435) (lf 8926265434) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1022439171270885398) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 140752253845564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1711436586065690684)) (node (node (lf 9961376916589078724614) (lf 12483035194) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 837768498751226002) (lf 1153003977374351372) (lf 837768498751226002) (lf 837768498751226002)) (lf 103367511432038939215151126) (lf 3277083)) (node (node (lf 711652314142883974) (lf 9298086841542593069086) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 7010591491709087449108) (lf 1548349) (lf 1548349)) (lf 139652943757518) (lf 3318163)) (node (node (lf 794655) (lf 954876377143345230) (lf 794655) (lf 794655)) (node (lf 127008023060679) (lf 1153018272770555942) (lf 127008023060679) (lf 127008023060679)) (lf 8389500973) (lf 1106010))) (node (node (node (lf 188423) (lf 117658348077086) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1022424878693253158) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 140752253911108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141304358887647)) (node (node (lf 5435957263) (lf 14227816532) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 999920072951316492) (lf 103915996995733) (lf 103915996995733)) (lf 999917328870719638) (lf 3440941)) (node (node (lf 12416393367) (lf 1144001175227334686) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 140752253517844) (lf 138551150198964) (lf 138551150198964)) (lf 1876069) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 116555749523540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 8191201142220318539824) (lf 13490512069) (lf 13490512069)) (lf 1958119) (lf 16912539772))) (node (node (node (lf 1384581) (lf 125355869110316) (lf 1384581) (lf 1384581)) (node (lf 11476983951) (lf 1022435875017654328) (lf 11476983951) (lf 11476983951)) (lf 14430150867) (lf 3383707)) (node (node (lf 1812111379) (lf 917594) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 8191048001141289992206) (lf 34638307581975) (lf 34638307581975)) (lf 52232909905947) (lf 3375425)) (node (node (lf 102265185853578) (lf 9371783757939645825076) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866527) (lf 990896381692985366) (lf 140200551866527) (lf 140200551866527)) (lf 1876137) (lf 3391869)) (node (node (lf 1384489) (lf 138546787516512) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 7969840217733447778360) (lf 1695947) (lf 1695947)) (lf 811059) (lf 927840488210939956)))) (node (node (node (node (lf 548875) (lf 1026922978548154426) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 1022418280415428628) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472298791108) (lf 990896384243122236) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 2105529)) (node (node (lf 11476885643) (lf 14362001462) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 140752723771472) (lf 3691421747) (lf 3691421747)) (lf 990910679573217428) (lf 3277077)) (node (node (lf 954846693886673028) (lf 7600869293167915466782) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 1153035863346249742) (lf 105016045559987) (lf 105016045559987)) (lf 69825364451415) (lf 3490135)) (node (node (lf 105014032031887) (lf 1144040757645852726) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 7010591500505180471332) (lf 1613893) (lf 1613893)) (lf 1958091) (lf 12080701492))) (node (node (node (lf 1597603) (lf 8926396512) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 1022424877887946778) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 8191246185913173721150) (lf 114912858267791) (lf 114912858267791)) (lf 141304224522429)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538930286613) (lf 1153018271025725452) (lf 33538930286613) (lf 33538930286613)) (lf 119311441748119) (lf 3277089)) (node (node (lf 963857191810515078) (lf 963857188119035934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064504365) (lf 7674692292762348781588) (lf 33539064504365) (lf 33539064504365)) (lf 6510338137) (lf 3490145)) (node (node (lf 1335331) (lf 963883577471844430) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1153025969352065062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2072813) (lf 15301640197))) (node (node (node (lf 1237127) (lf 126454441230366) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1022420481317765168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 990910679236673616) (lf 53331750412361) (lf 53331750412361)) (lf 140754603065566)) (node (node (lf 401425) (lf 138552693194836) (lf 401425) (lf 401425)) (node (lf 101716973625493) (lf 5682272792713718054926) (lf 101716973625493) (lf 101716973625493)) (lf 53332287348761) (lf 3522869)) (node (node (lf 14564139161) (lf 9371756731943835041836) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 7010456384819777716246) (lf 4228341815) (lf 4228341815)) (lf 107598678076771388835266596) (lf 3457393)) (node (node (lf 99517413531813) (lf 117655261102166) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 8191210149419573297200) (lf 14027399365) (lf 14027399365)) (lf 1657386792662171728) (lf 17046757502))) (node (node (node (lf 1646737) (lf 139649520484396) (lf 1646737) (lf 1646737)) (node (lf 16040583311) (lf 1022424880169648188) (lf 16040583311) (lf 16040583311)) (lf 14430134419) (lf 3260681)) (node (node (lf 10403094675) (lf 15435874400) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1153012773601722382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12765696388194831515674) (lf 3227973)) (node (node (lf 2080595991) (lf 98963563429940) (lf 2080595991) (lf 2080595991)) (node (lf 4228358193) (lf 1153040261929697302) (lf 4228358193) (lf 4228358193)) (lf 893003) (lf 3506557)) (node (node (lf 3288670245) (lf 1022398488668962828) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 7969849224932702535736) (lf 13893197963) (lf 13893197963)) (lf 1859763) (lf 98964972765236)))) (node (node (node (node (lf 1138821) (lf 113258623877198) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1022435872601735188) (lf 11611234443) (lf 11611234443)) (node (lf 1062970471896088716) (lf 1153030368875036732) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1024123)) (node (node (lf 9887652990688889487364) (lf 15435874358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 140752723837016) (lf 3691405331) (lf 3691405331)) (lf 1761367) (lf 3211543)) (node (node (lf 1237015) (lf 86868935229470) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1153043559927758862) (lf 103916399648923) (lf 103916399648923)) (lf 69825364451359) (lf 3277145)) (node (node (lf 122606218043535) (lf 954865383100809274) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295802051) (lf 7674692301558441803812) (lf 14295802051) (lf 14295802051)) (lf 1663147) (lf 12483354682))) (node (node (node (lf 172037) (lf 1135032459349426276) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 1022418281489170468) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439695047) (lf 1153035866567475262) (lf 122609439695047) (lf 122609439695047)) (lf 140754468700348)) (node (node (lf 113810124955787) (lf 13825163342) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593337380) (lf 7010609501709550452748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122609976631495) (lf 3260709)) (node (node (lf 5972893719) (lf 86868935524382) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 7674701299961603538964) (lf 8389107765) (lf 8389107765)) (lf 1859683) (lf 3457381)) (node (node (lf 11208532131) (lf 1144027563506221134) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 7674674293757002055728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211047) (lf 15435874311))) (node (node (node (lf 598057) (lf 98967589650476) (lf 598057) (lf 598057)) (node (lf 12819243179) (lf 124809335144496) (lf 12819243179) (lf 12819243179)) (node (lf 12396644407632502259728) (lf 1153043564356943952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140203706269886)) (node (node (lf 11879456911) (lf 125358687682646) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 7010438366023221690382) (lf 828761849185206420) (lf 828761849185206420)) (lf 12691792317210304249880) (lf 3309881)) (node (node (lf 10404368998033136959498) (lf 963864885774172204) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523341879) (lf 7305658333195195957270) (lf 8523341879) (lf 8523341879)) (lf 13208400242012121219110) (lf 3391859)) (node (node (lf 8412526037914533249156) (lf 1144031961552912470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712329) (lf 1153030368069730352) (lf 1712329) (lf 1712329)) (lf 1657386792527724592) (lf 837764097616855084))) (node (node (node (lf 7379454317793767374980) (lf 116560312827956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071961176731369614) (lf 140752723607612) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 48933972254741) (lf 3195149)) (node (node (lf 12013723795) (lf 15301738596) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 8191183109130111352846) (lf 3825639465) (lf 3825639465)) (lf 1826911) (lf 3260743)) (node (node (lf 2080563215) (lf 1135006070466150452) (lf 2080563215) (lf 2080563215)) (node (lf 499769) (lf 1153022670011826202) (lf 499769) (lf 499769)) (lf 909387) (lf 3408255)) (node (node (lf 11879653543) (lf 1022424876948422668) (lf 11879653543) (lf 11879653543)) (node (lf 14832722117) (lf 1153029269094957112) (lf 14832722117) (lf 14832722117)) (lf 8389566549) (lf 102263507337270)))) (node (node (node (node (lf 1138823) (lf 1135023663256404052) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 1022424877619511318) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1153035866433257532) (lf 44535523106831) (lf 44535523106831)) (lf 2072701)) (node (node (lf 11610988683) (lf 113262180548666) (lf 11610988683) (lf 11610988683)) (node (lf 12148170915) (lf 6051198665889813790732) (lf 12148170915) (lf 12148170915)) (lf 65426915254343) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 837756399626174494) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855787295844221082) (lf 7231862348601457147924) (lf 855787295844221082) (lf 855787295844221082)) (lf 140202699579599) (lf 3440987)) (node (node (lf 999886538786652302) (lf 1135009369001033786) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 8191210142822503530532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389533805) (lf 14228185172))) (node (node (node (lf 1220741) (lf 10603642910) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1022435873675477028) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 999920076306759742) (lf 131406606491791) (lf 131406606491791)) (lf 14093884496544902529086)) (node (node (lf 1187857) (lf 13825343566) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 1153025967607234572) (lf 103916265447603) (lf 103916265447603)) (lf 999917878962176198) (lf 3260711)) (node (node (lf 466969) (lf 1134993975838244894) (lf 466969) (lf 466969)) (node (lf 139100906021045) (lf 1153035863748902932) (lf 139100906021045) (lf 139100906021045)) (lf 1876195) (lf 3457383)) (node (node (lf 12013887651) (lf 9371981930616901648462) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 7010609521500759752752) (lf 5973286983) (lf 5973286983)) (lf 7449927759) (lf 1106032))) (node (node (node (lf 1384583) (lf 116559775957036) (lf 1384583) (lf 1384583)) (node (lf 12819243151) (lf 1022420481854636088) (lf 12819243151) (lf 12819243151)) (node (lf 1728595) (lf 140752388325470) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 6493947546356924235790) (lf 34638441930791) (lf 34638441930791)) (lf 14564384921) (lf 3473723)) (node (node (lf 102815008776331) (lf 1026915280557473836) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705567) (lf 7674692293861860409366) (lf 69823216705567) (lf 69823216705567)) (lf 1071983720075411622) (lf 3449251)) (node (node (lf 10846928731713944436742) (lf 138546787516506) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107553867) (lf 140752253747248) (lf 6107553867) (lf 6107553867)) (lf 974947) (lf 1035922481221517356))) (node (node (node (lf 1812062219) (lf 125356405981236) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 140752723673156) (lf 3288703017) (lf 3288703017)) (lf 119311307530437) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 7969840194643703595022) (lf 101716906541208) (lf 101716906541208)) (lf 53332690034719) (lf 3457359)) (node (node (lf 6375596047) (lf 1144013269855240244) (lf 6375596047) (lf 6375596047)) (node (lf 1597507) (lf 1153025968546758682) (lf 1597507) (lf 1597507)) (lf 1007659) (lf 3539327)) (node (node (lf 12416524453) (lf 1022418280012775438) (lf 12416524453) (lf 12416524453)) (node (lf 14027366541) (lf 8191291218610912624696) (lf 14027366541) (lf 14027366541)) (lf 7852433461) (lf 125353251864630))))) (node (node (node (node (node (lf 548871) (lf 963872583764852794) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 140752723230734) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 140752253812792) (lf 14832672909) (lf 14832672909)) (lf 7986798647)) (node (node (lf 10403045515) (lf 12482723894) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 1022435876628267088) (lf 11879686289) (lf 11879686289)) (lf 119311307415701) (lf 3178773)) (node (node (lf 117110136283283) (lf 6862963501421172195358) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550600218) (lf 1153025967741452302) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332689936415) (lf 3490133)) (node (node (lf 87421577519247) (lf 1144031961552699446) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 6936768495413189017636) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 11543830572))) (node (node (node (lf 1597579) (lf 125353251864666) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1022407285701640218) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1153043563014766652) (lf 114912858300559) (lf 114912858300559)) (lf 14020088513050675347516)) (node (node (lf 81605370651179753903570950) (lf 125356808634426) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 8191093036038052151308) (lf 1482805) (lf 1482805)) (lf 103367511432038389123694614) (lf 3178785)) (node (node (lf 7895918115861830975622) (lf 954849989938020382) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 7674674278363839266836) (lf 4094124085) (lf 4094124085)) (lf 122609909481630) (lf 3375457)) (node (node (lf 794649) (lf 954876378217087054) (lf 794649) (lf 794649)) (node (lf 118211393151171) (lf 7674692302657953431590) (lf 118211393151171) (lf 118211393151171)) (lf 16980484325) (lf 1089632))) (node (node (node (lf 319495) (lf 10603937822) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1022435873809694758) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1153035867104346182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141304358887615)) (node (node (lf 139277) (lf 14227865684) (lf 139277) (lf 139277)) (node (lf 99517816152213) (lf 140752253452300) (lf 99517816152213) (lf 99517816152213)) (lf 1777753) (lf 3457325)) (node (node (lf 14563877015) (lf 9372080983420424912926) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198956) (lf 1153043560330412052) (lf 138551150198956) (lf 138551150198956)) (lf 64328208785445) (lf 3375473)) (node (node (lf 99517413499043) (lf 1135023662652325972) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 1153024870511509552) (lf 14027399367) (lf 14027399367)) (lf 17114718415) (lf 17046683653))) (node (node (node (lf 1646725) (lf 126455380754476) (lf 1646725) (lf 1646725)) (node (lf 12819193999) (lf 124809335210040) (lf 12819193999) (lf 12819193999)) (lf 14295916739) (lf 3178761)) (node (node (lf 1812127763) (lf 16912449626) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 1153006176531857422) (lf 65424633159703) (lf 65424633159703)) (lf 12765696389844703002698) (lf 3408193)) (node (node (lf 102264984453258) (lf 927840486801653812) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325151) (lf 8191210135125922136086) (lf 17114325151) (lf 17114325151)) (lf 126459139653800) (lf 3416479)) (node (node (lf 2751782949) (lf 139646433362016) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 990895284463042616) (lf 1663171) (lf 1663171)) (lf 679987) (lf 954862085975212084)))) (node (node (node (node (lf 286739) (lf 102263507779642) (lf 286739) (lf 286739)) (node (lf 1417387) (lf 1022420479438716948) (lf 1417387) (lf 1417387)) (node (lf 990906280788394124) (lf 8191210156016643063868) (lf 990906280788394124) (lf 990906280788394124)) (lf 17248755897)) (node (node (lf 13624369291) (lf 737334) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 124809335472216) (lf 3959857203) (lf 3959857203)) (lf 972894631594852500) (lf 3293461)) (node (node (lf 7822230218758660702340) (lf 810734800788160542) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559979) (lf 990910674807488526) (lf 105016045559979) (lf 105016045559979)) (lf 52232909938719) (lf 3178841)) (node (node (lf 122606218076303) (lf 138546787516470) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 7231952429390097743908) (lf 55531042054213) (lf 55531042054213)) (lf 1958059) (lf 1089590))) (node (node (node (lf 7158066364012550996100) (lf 139646433230853) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1022431474957811738) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606508239) (lf 7969930293024530235454) (lf 131406606508239) (lf 131406606508239)) (lf 139104127525053)) (node (node (lf 10671497359) (lf 139650460008506) (lf 10671497359) (lf 10671497359)) (node (lf 31339638464533) (lf 6936804511016068513804) (lf 31339638464533) (lf 31339638464533)) (lf 122610110881991) (lf 3326241)) (node (node (lf 1677910037) (lf 963857189192777758) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 990895282047123476) (lf 68723570860085) (lf 68723570860085)) (lf 6510338129) (lf 3514795)) (node (node (lf 2617548835) (lf 9371909873022863589454) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1153035864956862502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484269) (lf 15301910628))) (node (node (node (lf 1368199) (lf 10604118046) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1022424879364341808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 1153040265822011472) (lf 62127843434569) (lf 62127843434569)) (lf 140754603065534)) (node (node (lf 663569) (lf 139652204838996) (lf 663569) (lf 663569)) (node (lf 103915996881045) (lf 6124994650483552600078) (lf 103915996881045) (lf 103915996881045)) (lf 103971162662587912732344344) (lf 3408183)) (node (node (lf 1269787) (lf 837764095133827116) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 990876590483390486) (lf 4228341791) (lf 4228341791)) (lf 15369543845) (lf 3482023)) (node (node (lf 125906229502117) (lf 1144031961552732246) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1153025970023153712) (lf 14564270277) (lf 14564270277)) (lf 1657386792662171696) (lf 1134993976576671774))) (node (node (node (lf 1384601) (lf 12080037940) (lf 1384601) (lf 1384601)) (node (lf 855780697633505422) (lf 1022425979681292348) (lf 855780697633505422) (lf 855780697633505422)) (lf 963886882651390098) (lf 3293449)) (node (node (lf 12013707411) (lf 917600) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 7010555459613533536270) (lf 1515577) (lf 1515577)) (lf 104576584825607806998102042) (lf 3260741)) (node (node (lf 2080595983) (lf 1026919677798645812) (lf 2080595983) (lf 2080595983)) (node (lf 516157) (lf 140752253534230) (lf 516157) (lf 516157)) (lf 892971) (lf 3539325)) (node (node (lf 3825541157) (lf 1022401787203895308) (lf 3825541157) (lf 3825541157)) (node (lf 14027415749) (lf 990896383974686776) (lf 14027415749) (lf 14027415749)) (lf 1728691) (lf 1026919680013271092)))) (node (node (node (node (lf 1204357) (lf 113258624057422) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 124809334915092) (lf 1400995) (lf 1400995)) (node (lf 1062970472298741900) (lf 7969930291925018607676) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1040507)) (node (node (lf 1206973497100812292) (lf 917558) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959840803) (lf 17181728988) (lf 3959840803) (lf 3959840803)) (lf 48934106587207) (lf 3227927)) (node (node (lf 47832447049751) (lf 1134993975837900830) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399583387) (lf 6789077440436839301140) (lf 103916399583387) (lf 103916399583387)) (lf 69825364418639) (lf 3342681)) (node (node (lf 122608365592727) (lf 963872582355566650) (lf 122608365592727) (lf 122608365592727)) (node (lf 15369543875) (lf 990895283120865316) (lf 15369543875) (lf 15369543875)) (lf 1071986468854513834) (lf 13825515598))) (node (node (node (lf 303109) (lf 138547391594608) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 1022420480512458788) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 990910678028714046) (lf 122609439694991) (lf 122609439694991)) (lf 139104060407996)) (node (node (lf 13892706443) (lf 13825212494) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 8191201122429109239820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 122609976631447) (lf 3309861)) (node (node (lf 204821) (lf 1134993975838195742) (lf 204821) (lf 204821)) (node (lf 8389107757) (lf 990896381558767636) (lf 8389107757) (lf 8389107757)) (lf 827491) (lf 3359079)) (node (node (lf 11476967587) (lf 113257214640206) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 7969822198936891752496) (lf 1646665) (lf 1646665)) (lf 8523751535) (lf 15436144742))) (node (node (node (lf 79791760605869320014184452) (lf 11543167020) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879669903) (lf 140749300326448) (lf 11879669903) (lf 11879669903)) (node (lf 12396716473473078722576) (lf 999920078051590232) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 17249067261)) (node (node (lf 14026940559) (lf 126458199326806) (lf 14026940559) (lf 14026940559)) (node (lf 846776247694688404) (lf 990874390923231246) (lf 846776247694688404) (lf 846776247694688404)) (lf 14564384981) (lf 3359035)) (node (node (lf 10404369013426501148690) (lf 94565516918828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523341855) (lf 7010555464011580047382) (lf 8523341855) (lf 8523341855)) (lf 108203214782563297027211302) (lf 3424627)) (node (node (lf 8412526040113556504708) (lf 7516979290) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777865) (lf 1153035865627951152) (lf 1777865) (lf 1777865)) (lf 974965) (lf 954857687928700972))) (node (node (node (lf 1006739467) (lf 117659824472116) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 1022424880303865918) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 12544308436063486623764) (lf 3244301)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1153022669206519822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332690034775) (lf 3342663)) (node (node (lf 4228112407) (lf 9371972909123995729972) (lf 4228112407) (lf 4228112407)) (node (lf 499761) (lf 7010609509406131847194) (lf 499761) (lf 499761)) (lf 909355) (lf 3441023)) (node (node (lf 12416524455) (lf 1022431474018287628) (lf 12416524455) (lf 12416524455)) (node (lf 13624713357) (lf 8191246182614638837816) (lf 13624713357) (lf 13624713357)) (lf 8389566517) (lf 116557158711350)))) (node (node (node (node (lf 1204359) (lf 117656670388310) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 1022425977131155478) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 990910677894496316) (lf 52232238784527) (lf 52232238784527)) (lf 1711436586065756268)) (node (node (lf 11611021453) (lf 116560715481146) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 7231790286609372577804) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3162395)) (node (node (lf 118207768879251) (lf 9297996769550045495326) (lf 118207768879251) (lf 118207768879251)) (node (lf 855787295844155546) (lf 7674584206371291693076) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976598687) (lf 3473755)) (node (node (lf 999903581552459926) (lf 1135009369001164858) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1153025969217847332) (lf 1630279) (lf 1630279)) (lf 7584194605) (lf 14362386518))) (node (node (node (lf 1351813) (lf 102265185058846) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 140752723410980) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 140752253861950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14093884496544902398014)) (node (node (lf 1140973581) (lf 138552290541646) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 990906276626694156) (lf 101716973740197) (lf 101716973740197)) (lf 999917878962176150) (lf 3309863)) (node (node (lf 729113) (lf 1144001175227203614) (lf 729113) (lf 729113)) (node (lf 139100906021037) (lf 8191327227616722354196) (lf 139100906021037) (lf 139100906021037)) (lf 1892579) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 1135020364117442638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 7674692308155511570480) (lf 5436416069) (lf 5436416069)) (lf 8523735119) (lf 16912449541))) (node (node (node (lf 1646727) (lf 117659287601196) (lf 1646727) (lf 1646727)) (node (lf 16040583345) (lf 1022424879901212728) (lf 16040583345) (lf 16040583345)) (lf 5839167571) (lf 3416479)) (node (node (lf 936845489248256140) (lf 786522) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638441930775) (lf 6789095451536813932558) (lf 34638441930775) (lf 34638441930775)) (lf 14564368585) (lf 3506491)) (node (node (lf 837756402512576650) (lf 1035922479812231212) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 7969840199041750106134) (lf 69823216672799) (lf 69823216672799)) (lf 1892581) (lf 3187075)) (node (node (lf 10847144904496058220550) (lf 139646433362010) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 1153043562209460272) (lf 5302214667) (lf 5302214667)) (lf 974931) (lf 94566926385196))) (node (node (node (lf 9597722763) (lf 126455917625396) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 1022431477910601798) (lf 3288702993) (lf 3288702993)) (lf 119311307530389) (lf 3211535)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 990895281644470286) (lf 1531963) (lf 1531963)) (lf 53332690001999) (lf 3490127)) (node (node (lf 6375858207) (lf 9372080995515052818484) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1153035864151556122) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 10604290078)) (node (node (lf 1384613) (lf 1022420479036063758) (lf 1384613) (lf 1384613)) (node (lf 15906611409) (lf 1153035866164822072) (lf 15906611409) (lf 15906611409)) (lf 8523800679) (lf 8926396470))))))
set_option maxRecDepth 524288 in
private def p26313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fc1c383ae9b6711942474db189ba130266ec01d003e05823b2c851034a23c239ac6e10dd61cd2313c6150c4d1ca639487648daf185466e46658cca1b5a6d7c5f30b42188630a86208feb0d541a887f48fab0cdc19587d49b5b0d5c68f46c78e9e1b1a6d5c3550fa536a65cc8b33055e2faa6d3c6d10ed131a61ee8c689b4b00f401f8c868c47185431142338466165a6d1c4630a1a13a266ec6210ee333743b846fd8e9e1bf26d0c50d0c75189e31386d69a3f185468f862089ab11d426a4d9f895617c26cec1db04e11b2e0e186ca9b370a942f847358efa3472365c5a30a6e17ec199828d05e2152c15a87350e9e1b2a399c2090652353a362c7330eba1b126ccc28d05e20ba264acc950bd1361e6c380569b2f015c6c380988e7700f4020848f098e14ca38cc7190ee61c9c29946fb8e761d7437d4d9589ae12f26c9c74f0e6936462dd85528cd71d6c33580568d5f1c0c0d586e30d5d35ce02b8d730389363e399875d0ed136360a280749b1712bc25981a29b1335f4269470f8e1e1a4e3af86929af71cf438f47558ece1d542f44711835635ec34b44d589aa040c38886898ec21a2226ac3c109a9361e6bc8668935f038c08d49ab935613dc27c84fb135d26ae4d589bb0a16274a4d5c50d0a2226aa6c2c9b10a2e272a4dac9cf09fe26d24d4c5010a0a26a233ac147024905660ac86749b070bac3bb86d18eba1b426c0c5fb0eaf1d743ab85e88e271d6c3894d7f8d4e19f63af867c9afb1c4c6bdc75b0d5535e63b086749aef012c2214d758cea1d8434a4d738d6219a26b8c73d0d9535be26a866d80ae19b438a46b38eb61aca6b6c0d700e93196632837a9ad7053403a416589ae13ca0b1c1650046058a6b4cc690bea15b430f4d67860e357c2774d658b4a0cdc3124d6385460a846864d158b9234526b0c6190522054463d84e91abf1b8437587229abb17043274d5b8c360d6c699420b8412082c0e2470b8eba1c2a6acc72f0dfd355e37586e08e7b1d3c39e4ce18c360d6c67047718ee21b5c31ec6170c7a17841814d5599161d8a6a7c61b069a338264ec61b069e05446a783050afe32726a9c46309ee139a6a8c61b02a213f42754d4f869e319a6a6c5ed0b2d33ce2cf8cf28e531d9c3944ce58a7233926a5c5ff0b7618ea6a4c3a10aa534163968d049a8f0f94206469f8ebe1a7a6a2c66d00ad1b5639286d49a87118c25246658cca1b023a1c5b70c7516063a185809a831854300863e8cbf197c3b24ce38c321dc43ba86650cbe1d8c38d8ce30ada189269fc2190b2d34f605c84449a770e6c2064d3986c6172432a4d378ee61c62682c61909d613a42ba8d048c83185c3204d358b7e1902699c6030c7d1cb630a87710eea199432f87630e3634ca330c6610e5934ce27584e90ada176430f4d3181e60582697c0f3025934b62db86030c7534ae26484a49a2f169468b863a9a53119c234802e9a4f0d9432a4d258e3219943a385d09a470fb41f5802e9a43185c30f8d1f99d2347630b85ff0b7618f22abc5390aad346e29f85c30756157268cc3e519f1345e67486249a2b0d8c327473f8cca1cfc2c047218cc21c82689c5110c2e344430f87630cca1c643b886e89a2314441ee85bf0c2e175c2ec863b1912139a687c7670e3534361f483e7005d3226644871a871317c4047838901f600ba685c33f0b5e092a684c2810b9d341e67387769a0b177c31d4d038a82150c0174d018c02145c31d4cff8b9e33f63b287670e9133ee631874699f316c46634cf78b6e33d630b863c99e70a042e84cf18b52165a677c0b904320d8413a4ced843209d2675c53d0b56331a674ccdd0ee1339e3ae873a8e831d042c04ce58742155a671c61909ce17643114ce185220c0a31dc6170c75337e38c8cdd8ee61d8a369c0570da619b63a2866c99b70e041d74cd9807e07cc0da81d4814300ec12080a099af1a240acc7610d51055e0ac800902ad03c607880ef0be1335614d831a99a717bc25e4cd1895217c2667c03d029201d2666c55b079632ea665c1b503a533262d48566998f084c2cb4cc3829a0f5c6614cc587ca165a65bc20f196d32ee0278cba9987013c0fb8074998303b40854cbf8b920da265ec0ed0292042a65dc1e3005a0ec265cc3c70852116a65bc5c504e532d602883cb00e932ce2af81d4996300ec6554caf848a328a656c2c905f932ae07682cd021532a66518ca78b62092a652c31102bd328e01d80a08d631d843584ca183e6013c0da81e28de71d7c37946278cca1d8c3134c9f8c2a1b5c36f86650cc21d8c39084e909d617642b68626993b179c2764c9b8b4e18ca64cc6170c060d7c3214c9787aa01d264ac7570eba1b6a649c06909c5324622f84c90945323e2e58448991b136c25e4c8b8ee61b5a63ccc790a65322632f87748a9b14dc2fd85a30a99321e14d82d6990b067c12e819c990713242994c81863e31fe2c4863698fb1a5c3ad86808dd3185c2df83dd0c76177c27346638cc61ba263dc151061531e6631872698ef18942b7830298eb073c639c53d07361542638c5f70b4a0ce43104c6d860a176c6364c6f8eea1b663b386d88a9b070c2a64c6d860e15bc3104c6b8c2e1c6438d86650cbe1d8c3ba861f0ad218ea3a0c7670e8131a630c846109cd319e30c8151060d31963728c638ee61dc2630c6610ef5317e034806f0511) (q (ReplayFast.packedGroup 6 0xa3472b4e998bea375a74bc0951d2b19e43464e93851e0c9c1824e91915638b44344e8f84320c8a746c70f09a13a2e07d846f004e0582744c1170c123a0a743c5af067e18ca742c0f3024d3a0e178828d05d51d860a8834f06561d82740c1a513c939fe2d7863286171c8c3908d570ef60c2a73ec1c30bf6152a73dc35f0e610c2e1ae86410c7e15dc2f0830a9cf317d43114e77841e093a73ac20f04e939ce10785969ce305441844e6f83860ad24aec5a10b4a2572736c46109d139ae0e782d69cd30a6c6e68cd49ccf0c542f84e65834a23ba731c61f19d218fa730c251080e154272fcdcd0641386e1f285c31c3539762bc84e69cb701fc0174e598286049272bc5390c0e1d5a72ac72d0c7d37b60338dec9ca7087c18f4e51880a165a727c5f70c45393633787628bc7178c2c04e4b8cd61a02695c45f1a5539262ca824e9c8f0a441824e45828e04aa721c6cd0bd139061f285269c7f160c3274e3d8b92193a48ac915034a262a1c4c6470712331a71dc465091938e61ca848a9c6f0c440b14e35839e38ce2d585509c6316a41ce4e2f867a18da716c32904120c1a715c5cb0b2d38a6109831a9c4f0a6c2f84e258b4217cc30f4e2384263352710c21d1c3f087c6944e1d8106328a708c4611c21386e1d5843e9c3317043264e178b4a0cdc3104c6b98d6139c2b685750c3e33a431d4e158bfa1d5a708c5f50ece31ac27387751c21384e63184e71c2315d431d4e0f804a0a926fcc53f075611946dc84d71bf1383639084e89c1733a43104e0983720742703c381075936466c8876c9c0b11942454e0382da2da2700c76d0c3d37fe0a482fc9bfb03c46fdc2c1021537e62f884c101ea37a26fbcd0f09cd37d61c886e300ad37ce2d386309bdb136c039807100da119465a83d11bd937c610c82789bdf0f5c3094ded891e130407581249bd703cc6f4c1450249379e10285668d73080417e46698cd21ae40ee4de584ea09dc10b81e29bc705240854de184320c6a6efc28f06093776078810a9b7736ec5ef4ddb839e0b426ecccdf0c41375e2d286208ecf343c32f87669bab13743094d3b8b5234ea6e9c5ad0c61374604380ba9b8717243264dc199be187a6d1c5ad0c65365e2d684f10c61364633085329ad313c41ce4d6782ee2b6a6b2c2030acd35861ee84e69aa703cc0924d498b8e1932699c70b094511062c684409a2f0e041d84cb38e821ce2656c72109cd32ae0198d9698f7186c6b34c778c2a345a636c1fd1965318630a8c768453082411449af850e37023b9c3591ac11d9e30a8d688ec31854636475f8c0a3522374c5110dd11d7630d8c7a8eb714e46304759808a26ba3a9c5391b211d3e30b8da2841700dc105474d8c32354a3a2c6151ac91cde0a282fc8e63185c699472f829232aa392c1fd19590c1e30d83068a9314dc2a44101806a04022a9c5390aa5071601b81c4872300e41c8439380720e4a04ac0330129025e0198096813300cc04c411b808a046a08ec045023904660228118820b00d408240a580860292054c0430151029e02180a68157010c05541df808e077a0eec04703b9040e01a8102874701241d1463f8c2e18fa2aac5390aa91b0e3b386c28e2f1d9c398466f8ee619ba380c7730e6d004e3a280128ddf1d1437746bd8e8a1af235ac7450d6919e63a286788d071d1434146f58e8a1c02376c7450de91bae3ad86ec8d771d6c35d46978eb61a5a345c75b0d151b3637586cc8e1b1cbc38647078e5e1c1a2c0c74f0b011c163a7874c8d931d7436446f18eba1c12371c6e30de11c0e37187168def1b8c38146bf8dc61bda35cc7250d7d1ade39286b68d431d84350465b8ebe196a338c75f0d7117a63ac85e88cdf1d4c2f440578ce2015a334c66f00ad199e33480568cbb199c02b40138cba004a370c6e10dd61df43214d358a2a0d740a883050bce185c183857f0bc215dc321871b8eea1d9c38d84ee9a5f185c69a43038c360c0a185c61b06150c1630d83048613186c184461f8c2a187a312c6150c49190e30b864289d7186427544ef8c3213ba273c61909cd13a630c84e889db1864276454b8a6e152a045c04b011519d60268674814303640504cdb80a2336a685c2131a1533be2e58cee9a0301346974ccd8b7e3402665c1f3199532f601e8cbc998307e46664cb1807a3302638c1491961078e02781e2876301441d843b580a20ed21d7c051075d0eb602883ac876701441d941d3807e074a0dfc543037d0e2e2a0838a822300f4088410d807a0432085c03d0215157629f855c824f01340934129809a04a2096c04d025904ae026812a8177012c05d410f807a043a092c04d0249044e01e811283a300fc0e841d9807e07620eac03f03a9075e01f81d6873b01041ce4c678c2a31c22a8c53d0aa12aa60258dc284530cc40a88c9f18cd089611482251551196e32d8012870f0ec42a083870be1373e2f880fd1b8d37362c9821f043a17c46e5c46b08da00ba6e4cc1d0a62308a6e3c5931b8d135609d803909a9371e2c880911a0537165f58379178d31862dd85548dff185c2df84250c86318437f4dc381ae109c0454dc1841e035c06d827319420932045c08b017536fe025804f04e536f62d181c3045927664ec850909f624da4ecc9d90a2a24f26dacdb500a2130a6ddc379181136e626b86129b6f135c2614db58986) (ReplayFast.packedGroup 6 0x46a7e6c5eb0a7e150426084bf08520eba7e5c1a5109d2a265448531151d3f2629e854303fe07527e3ca7d08ea2a527e1c4311db13ef627b8fb988c613a2533c53d0a82120c1ce4305860a299c3168f4707aa0f5c6df4f478a7a14fc6f38fc69bdf14fc2a084af07611e263c4878d00e936fe54a853115192a6601e8fb894cf16bc31883050c16299c54783d50a622a2253dc1490225299e29e853f0c1a359439a46df8a7a14fc02f805d0acd0c1619f86df060a18b4306853d0a7e1cd413d88ed11d6229447785ff0b760d442cd8f4719e91cd6533837914a90c167de83050e6926be0a68a9900e91cd61a88a7a860b0d042c9853d0a7e150c2d78735060a37bc0ea8d6504990c164d78735060a16bc3188639067e162c2c88dbf1f8602e420084429f8718e419f83689b7f14fc2a083b10a3e0da24d7c735060a18e41a0858b0bd6164c2f6853f0a820ebc2958525032e064426084d71d5203f44d7803b048202746df8d02935f16bc29f87350a820ebc18286390a56065c2f585250982135c29e839d0b16164420889af08b537be2c985af1f862a6614281fd04991cd61a0807100e60bf46f745358ce21972272c1fd03a90c161a58a99068221ec7de853d09ca23ac18287771a39139629f88ec860b17ec1478617064a14d42ff875709ca1cd418244e589ca237a6c2c639135636127e3cfc30acd3f166f78fc11f87080c534ca6906f229627e0c53d0a7e159a512ca851526127c5124fbd867e229236fc33f114a0d042c5887b11e6195c327864d069613d446f8fbd1d261b7c39084e908c23efe6cb88c69f7b05441b388489f77081417e4fb981da02046814fb78a7a14fc7dac07100de159a7d9c4851d513ec61ea8aed81ba116a503c045140e2b6a336c66d099d281e024804716122bb42ad8a06997706ec1524a07808e2bb40248b09140e3ec40f18029037612e465d81289de3051c7784fb1808e07e45764faf81d6042a7d6c38107393eae3778714897312e42f84fa995e60de457b4fa78d521a240804cbb80e201bc65d4fa583ee078a7d1c0eb028604a27d0c1b503a13e7e06c8ca29f3b0a8410e831a9f3707fc2a84f998b520e5c2a84f978b6209427cac0d901ba10427c9c46309dd3e463018cf49f1f0cd46d74f8d867a18ca7c5c4650be13e26300846318d53e1e2318f848ebf14e43af4f858c3e3e0e66f8d609f03171c2918d268e331c646b04f7f9c2e33f46844f7d850229627bdc45107ba16e42ce861f0ed61d8c37e8d37084a05bc2754f79828a04aa380c7010ec53dde3b58f758e0a17327b9c3ab097936863008da09ee3112c2e64f6f89e218da7b6cd570efa33d27b5c35519e93da62da8d089ecf33d42bb83029ecb0a041164d098b3e3422180c57b06021d52721cecd051a390a7b1c1ff03b13d866f186129daf16dc1a88ed69ebf0d441048ed48a2f0e8466685170ef21bf42114f5d9ac21c843b686249eb708241814f5989f6352a7abc27b0b9d387e2f78f2b1c3e0c8263ac5b118e93d561ca838a9ea733d41408f479e8e1de27a8c2cf09253d3e0e785ab04953d3638b87489e97318c67a4f498b52103420a80db0aca158c03a4f478e0a173a7a2c5f7065e18827a1c39b09213d0619586249e7f17d430f4ebd9e6e19d208fc0290046047c75e4f3d855e071279dc1451e7304a479bc0f701ea17c279ac07f01a6328c76c8f3387ca172c78846858d7e1a12798c21703c23cbe2e282709e5b160c2c68410882f15742b3440f882e161c207440b88160fe42cb46af819e1abc22a4f2b854208741904f0f87720dfc0818f0f07213ca61358f10998b0e742d48cc49e4f00cc065865c9e4b199c34481029e4716242ca84129e4300a40128166888f1afc34e44418882111a371c53118b519ee1c886e30cf53c7e03b8f1d9dd2029278dcbd508422bca78ccbff06ea307278bc0db08b5003e08c800f03b93c561e583b29e27160c2c684129e2316c47394f0f8dc61a42786c07300d6116a785c0f30ce93c262428f0781e20432767c59d1d9d3c162ce85f7066a1882781c5870b2a092a780c5af0c6d3bfe1f984030b2d11f623e85f0830b04bc071818502063bf405340f981f2020418a81669dfb1a2c3404efb8a9e0e7277cc0f90be13bde07181029deb06e40ea4ef3858e042a778c4b302513bbe24a84e29ddb03b40864eeb81ca040a774cee501291ade21484bb07591a3e35b868e9a2f0e0468b855f07393b9e03b80a7012e3b966bc867e9dc70404751811a9dc335e404b40a980ee02a276fc48502193b76073815502361a5c3514edb80f202540aa869f0ce53b6603f80d3017518f66318c8b0c793b5e30d85dd0b021b743bc863c8bbb17742f28ed599ea3b4e63783029da307ec0ea4ecf99fe187a766c28d056b0bc415a4ecb89f63952764c17502623afc07386810d2e046a763c0b906d1253e4a783371339305e610852f182d3b16694848e9d8715a467a45e18bc20c0a760c0e702313afe03e80a6845313f41144ebd9b9612fa75dc5ff1a3a341c3a94eb98bde12fa68bc3c51a2d3ade0d781c49d6b08f40e94eb3864e0ccc42c4d4d8432172c6a683209d630a6c757c21906413ab62d286249d570a6c19085930be13aa60a581129d4f084c18f4ea582023a8e34486949d4302040b04e9f810e058274ec6c9056d3a261a98e889d37))) (q (q (ReplayFast.packedGroup 6 0x3684231850d1bee1dd239fcd090e7e1d1a85fc32910b942f60a28126a17717147ab827099ab086466a50b981d6049a095cf790256050c16950b7852205442318c951c8d42d63018c63191633d42bb8d4ea16716842f9854a9e5742a479550b18b6e0ccc1409008a15f0cac310876319160d443018d4f0aee382a851c7630aee428a63dc51502a2190431f85770aea177c63d50ab87960eb2768c5b11f2e3b4412750a9804a00a40b04e0b9c1633d27adc28f065a3d6a82bc59d215139862d48e60a09f0f4c84444cf8782133a66bc13719ad04ee09d904ea04b0ee4812469b82661a6a087c149021d3d7627c8f5c870f01441c34c6d807e31b27b6c6031ed90e4e1de8392a0a716748294277830209da31ec3290c793fbe0738fee9cb304c482b411f80c6047a2bec0eb1cb1145e2df8516860315f41804f7b8a0e3dea2eec5710bb9427614890aa9f2316dc7c85019828e42727ffc1391ffd031606290189f4303147d05001826a4002856c13702053b9e05f8ee69e7b07bc79e4d1787a2345a73dc5091cf542561e59094a11f07fc847506b87d241aa762c1071d8940860fe90209d6f079c75b475f8b7a1d7a35bc3c70d6d02a605f80a89d6b07ec75a495d8b3a25723adc5ff0eb51d6609787588ea717fc3a9472f807a1cba808c07f2021281e0218a069f5b0f147d64a67879e299a7b7c5ad1edd381e1e28e0699b70f1466d4ccb807e332a7b6c35b1eda3382855c20906b60c0a83fc29f20fd42a67058f90a14f073c71a84071f2d429678883f70499428e6458302a1430d043194fab8a2213aa76ac5690ade3b526b5c2011ad513460fd81d0872704d41bf849f07263eac268509f8eaa1b3c174509d895a04a284dc1491e0d42661e384290765425e039806d051142562ad83aea127035c218818f1ba142462e58442a11f153c0ea46eb80721bac33580070721423606c906ea117163c2ca8448a11301a422d508784063712842c2670b2d420e0b78a0c992f080c64b408d811e02342cb508183f2078a83fc29d005d41f62578526899f133c1c8507b8b920d9c3275079853a0a7c69150538502385c67eccfd0ba1405e1e383ae84ef405c073905284df09dc2c7826ea0ef169c31b5067a0ce103283ac1c9037d38c67188412a0e7150429e839ca0e3127c60a506f8102328a836c35b112141ae04e9069842a0242833c5b11946103a832c1c3170d3f9e0718fe6a0730efc1bf841b20713bde0978ef68d370bdc34d8118a0c701dc8314c738b5231ca831c0bf012d418611b8596a07f0dfc81f505f80720efc6a2415982b2025a82ec3c900e9406603e90189dc301e401980cf0262011477086669f8706547e1505b878e10b41d647159a8a1c54269504fa09e040a82ccd450d5a06aa82bc16d035541462388eee8d2301e40658d872089094e348870320a10926124858904a53be607d8ef8a0ab10b422d4ec58046007c00b80291d89414e63e8118a0a3127c268504f8d221c0c268504d8046328a267cfab099d3e9e7d381aaa0970f441ce504987960ec2823c3cf09c541160658096a08701e404b50418a3a403a81fc3bb07453fbe098816d0e22046a36ac20500e91a6e36a869a9fcf04bc7f78fe6a07b01dc05f80a6a07703cc094503989420e8a81bc1ff1969194e2e3865299530204654503581da3b7a819c29b19a140c600b801f00e940be0dc82a4a05b005400e8074a0570afc2f84e8583163a12814c06900d60af417e50278012025a812c04906fe37d2811c20f18bd408615f81d4821f043c16085f0a03f05e47e74eeb826e3baa80ec2cb1979021604180850b2d3a162588e84a0370f4c0a384b109c53e8620f817d014d3bee1e88efa83e707cc7d05019883a029a80bc1811d7d3c9601a8f249d0b051c74250159082404e423851110a540460698ca2884f109c2198596a01f171c32a500d8a3a34e231ec351041218f2805c51d1a914026301835505e2319467a500786823c02802c25704c2165a801c18b1d09400624f811a9fff039415781009afb06ac6be84ce9ffb051c25881269ff704c4073816d0e2204627fcc43701153b7e0a58ede9fef10ec1d64c9380da324a7fac46509ae123a7f7cea30205335e0d58cd702053fb61e2843b1c0d325e06e8c969d9300e41e08d44941b01f405243058b5e0c1431986371d92164c506824b1fde3f22506c60d14193f5e0638098941b17b41698fed0802283443d860b1fad3b262d783050c6e13c431985910bda14f429f860d1f6e044c16881cd0ace0f541e88411047a3f6a518c0c11d9128be5188531145d3fb62c98fec8e33118438c4fd79fae0dd47f9ca630a622992506c23d0c1a28265048a3514ba0ac45064ff18182280a7f7c5ed0c1a0b4a7f6c2511fb2093a7f5c485141d3fa60978fe781c604627f2c7050e3d3f8e09f813714293f8601f803b04a13f7e0638fdd80f202527edcfdb14ba0ddc5254fdb86ea0de45264fd98a7a150c7684a0f828603ac0864a099fb2283c1558a089fb30ab41578a369faf29c42988a729fab00e401b8a389ae706bc6b94fd3818e033c4fb4def806a00e450844e5859a1392549c3c91bdd2a2e5498a870a5a2a2a549c5310a5e2a4a509ca150a62284a387c11b0e1e133a7e8c0ed022132c6658805b15313ebe0a18fae82b305640d544e58a7a150c2724fcf8262) (ReplayFast.packedGroup 6 0x180c8b54f3f8c024542641c5b70c811ca62288f3f0e52320a8e8c4c917b1472e301853a8aaf0e7c0ed85569d9716fc288863a9c030f748e54d058cae402a396c72d1a0a3b2c32087210bae15a470051cf8be6385a36ac3d50da9473658a817516e1472e2df90c09a93148c6a451c98a02471e3008742a38b11442ce85330e52187a8e1c4fb1c21470614685fd0ea93dae3018f6a9e9f083c7a751bf864a3dba8dec46509ae12fa8ddc6571b8546e621f8443017214a26b9c1e71ae5003e34b86bb001d46de03b80a4a36b090484651b39e6e04928d8c3cf0082012c06a8d6aa35f12b42f851ad97b22c8c23a8bd09e030cfc78051ab86e62fca8d4c0d90511004e00986a502a538ae10c8e2aa34f118c2858d609ea342cc6c78e248e1f31cc1cd8f5080031c3c000866ca34b0ca443650fd81c63c92369c6d30e6531ee1ae8c7aa1df16a487e50a9843a42a280cc32b21dd3e2627d8f88823f016c08f4e7d8a7a389a2abc5ff0aad168e2d18e7c81ef03dc80c5021837240828d1ccb500ea012c22051a1826e3c922bdc71d0e461d5c6ab857b0611467e22584128ca3193465f8650a33b343c3a6519b8b4e448a8ccc6650605465e05c8c8ea32b16e422885cca32716d42e651918e961732771c0e31dc5463e1958904938b270c27d89c4a31b279427d89dca317363c30f5189864e21d28c3c3271105461622885d09eaf16dc2e64e6389f6398a387c1350e1d3d3e7ab8f4ea11f06d48474f738a3e3dca8b5c2910c3613ec230916a937719bc28889baa3070e3424850a18b5e42828bfc5cb22fd34d62e58e7498f734d46378c7aa303045c5a8517f817209ca8a9c4fb1ab519be2df85110c8514ee148835b22a50e961078272847f0e9425e4231846208fc2cb42938a760a4c33751619b9634348b0802ea2fb3b54705456b88c215aa7a5c5cb1ce53b0e0e78e35080e0922096c0f50259189e31383028ad73b0c2b585711e96187a82bc5b720ad3a7e0c78e9ea2f7167430f4ccf8402333a726c5371c9a38928bcc3a7071545de2db85bf136d45d6026804b03353a7674e8768a2e708247b651719e6e04b28b7c145025145b61078f4ea2d7356c6de87770ae21d5a7e8cfd102220a8c18e4ec38c2a1d543ab87750ed23b0a3a7c74f19123682734c33d1cd145a62db8da0a2ab02340b34dbd8c3218ec3bb91550ee91b163628dbc92770c2c49d51678eae1c7427351658c9e19442e38526a2c702e40d14d339a661dda2c7c58f049d3b0e761861ea2c30ea48afc3970715155e2dd8556a2bb14344964dc19b8231a28adc59b0b01456631e86c0a29f2edc5f65143858617c285cc6d90bca1d025abc03f007a0b5a577c1432171272e5ab817515dd26768ac88628617054428a830b09d1146628c89ca92c3453c4b08335133931165a28c5908ea31124a7d143129d44fe89f88f0a2b30cdc47851578a2231a28aac7571cbb343c72e45dd8c2e17728a9ced5215d44f630d86d9227945462868e109e973d2c3b14f679c4a23aa4ddcc891ac117a636d89ba8bbb17742f487571aae26ee3bb8f668bbb15ec2ee49b19376146c28a89b09377276c28989baa29f0cac193897492b305f45804949929225d4199895892930cd419b8948a29b308c60984751665452e28a8e10a2930f2c2615147980e0de45ee51458a3e34f28a1c32b065225628a0c5210ca144fe19a887aa22b4454191513d8bca1d52693c5211a4d44ee1a78306a273357c736513787ca104289ac19b0c920672752c0e3025e3a92899c3672263148c8075121867a4482897c08d21f144b62288c4ca2570ca4431512986c63782739c5af060a39ca88dc5c922351cae382872aa24f169c2a851258a42195288dc5212235448e020803f0aa144861b18cd4a23f13e4634511d8b92446e1b38654a23314e42de83dd0b011b36366876ea22f0cd4442511584260d222f2c57b0bca0c0a32dc65b0ce5444e0a888e8863f0c8c18f829b069144462d48410a21f172c222510d84320d8418f510b853643126aac2f106f51b4e6aa8e1685ef1b4c17b5109991634dc1958c9c8d7b013c028855c8a6b165412642ed83ba1af434c41df85d60bb414980470a6a077a883c0a7220b35fc0d5415980f2031c0ac510381ca0402752cea502313e9e07281371f4d44061408bc2a1ef14e487b50ff81e204426cdc02b005a366a117c5a31b261b1c87f822f071a024c20750ff8b4615222aac1db0aa943f60168397219143ee0408166a1f33be40b34f4d9e9a173287bc6050ead42962d8820f0a7a38d40e790a4a1eb085c0f081bea1e700fc01d8248a1e31b9c1bd50ef865221aa876c3e50825242648f8329121143ae0a48eeca1d3084c14d833b0641388e19d8e2288130d8c10c831e87ef0fdc20485969d1f0d8c7474bb397c20ddc5d950e79e9a173a872c3cf073931fe63f8320a1c7343c37350e186c2335286fc885066621b237bc0570dee11521d4c051075200ba832c33320c9437606d906ea1b7166c7b48f4d1cf943661018288976f0dc45db50d79df205825dbc373176d435623084eca1a7013402581a299a70374144467599a619d426250a9854242a419150d18b3e08ba867c40f0826010468650cd8c3211843aa50cb81aa0a22864c5511f36074269ec5cb1a79431e1aa8f90a18b08641b08322a1870d5c28a8640a183)) (q (ReplayFast.packedGroup 6 0x3b8e0b791052105396e0678ff09c970b3c7e44def825e3b8a6c2c12f21f928961988620944731f43ac49a99352361250fc5f30b42462a24cca251446126424d8a1e94472a042508a22943b01340798a1c9ae714f453ec53f1ac929de31684f294db046c34e870309a529ae02680510981297e073811a949f012c72d4a4581d6340a51cc48513c1286e0258a1a945b14fc2a091f8943b150c2a0803b21452846343867d1403030484142f780f2032404a413985ee297c1b8837914ee293c12c813893eb039453546698b22161420842f78c1a29f209cca45027a29b409c90b303d6011c29e85430cd23ad47ec89f5054e00cc17b4669808e28e47ea81af0cd104e68598139007a07ac02385910b2614f42a182e105ba287453b804d01d615f4681816b032606240488a01145a3ad409e8a11141a3f547254a1181820974500413985de3df45088a39055e04e46f7804714da42cc6b9822112c942ce29e853f076e35927bec5ed24460b4c7ec4a6d819a293c1ba80c1018e29b450089f51ed301fc0504a6b826e04024d1c1eb05c20772369c04b009e09e2068c0d10da61962068ca6b01a11b4e4d180d181a21b4c7b4837114953da61b986d38da6226a514c5b51d9d1b4e3698a6b14512a362c885851f2a104481680a094d70344534c53d0a7e487a52ec53f0a8607d40f146d38da61962514c0d10da619645344a1b807a150c2a0808701da00ba4fec311068925fe88988528da71b4c4d180d114d218b44bf49a3860a25924bfc0d10e69259690d90d8929b14fc2a190808da748344d18a6b0da625fc859830501a217b44a68a2905a125364b2894d0e661b744be87051ed125fe4d18a6b0da60c14068897f15191b4e0688a5d0da60bc4068888512ff17b42c9832114ba3df429f91e105a20b4c4ad8ca124511b4e85990df1436034452e8f7d0a7a0da40b58189032628ac7ed89fd00fa09640608a43014a1a0435990e712ee25fc4b28fd90be628dc3698eb6a1cf17b429e854323c20b441698eb52449437e0688a5d0a7e150c1709081148542ce06882f114b93df6026804f1ef9268e4d190b3060a437a859d1171209268e3e685ed241a164c8598321134618748f149a38bda164c90690b306420344168918f13460c14514ca291fb542ce85990e6a31f4694182918ea1cf03442f691e105a603b468180870a7e0b44650858b0b2609cc5148305120942ce06885ed23c20b4c0768d03010e14fc1688ca10382162c2c9853d11f209cc2d0827b120616d487390b2a45315f47be520d8a7e23fa7d2ca9900b241ba7beca1b05c2290a54ac07100e60bf2546c89b0a7a21b444286cb8d9623e2524c659152d28fe0c882789417052490649ed8a7e150c7d249e993ea27e423a89ec93c718b432c49e1859629ea4adc15b02ba340a418ca0b14a520be0c8832081a348ac90d820513ce1834068895b05123df2068c2051f6e0bf4153922b0a7e278c4f385b50a7a379c1ea83b713c220c4417860d0c22150c0f18221060a27a454a8a49151a48a4068813f06ee35cc53a8725147d48ae30686111b7e14f429f83d51bcd48864368329115d3f5e06c8fc7a05a328a514c53d0a864882513cd791fad28667e38a1893df289c514822713dd28ce0f781f1146527fe1c6848e93fb27f41ba89fe882f0f5c20b518ba31615224dec5b50b7226f2904d2090e91282e5058475149d27ee51f8a59044e27ea90dc53d0a7e01b6036921aa3bb14fc2a091dca45317cc7675227879e41ca912c0eb1b8d488e29e8543047648860fd81d2a43f184c1eb8d64a43b0f5c2b3521b80d6159a5cbc2ad055e2e5a90cc3d308b535b61e98d6ca42f2e8c5ef8227159148562ce8d12a427314c2978c5ca42331642988c52a41f2f741b98c3ea22b445418e4e9d9d3a1882906c2cb05f9311e5868421188d312e62a8c4b083a2c52905cd4b1151482632f8e24a40f170435e5037807e40da902c3c91de212cc01583aca407480c280850d13ad480e4e884fb1399206630183551b31205e40c8817005d48061aa8d1ca20f01dc88351ff86ee0dcc608505d80a241728fec3e5072a45e28fdcd7b19c9400e0a290029eb70d447ad509f851a17f4178909e9cd70cd47354b0582de2c12887c3e5221d47e61e383b0a3ef176c3104ce58c0a33928fac45f0c0217728f9c5ff0c8538562308e14a3e30fb405a8448a2b714dc8ad473f8b3e1cfa8ccc59f23323d928f7c7630c493b4e2f990ae8daf0d4436b91ef0bb63b4a8f7ccf50bae1b5a7c8c35b1f2147b62ce8620a1571c843bd87231aae0d442f043858aba0e1485551eb83fe074a10ec2a1043a0c8a8f4c0850141479e7cf8abca2fb2d840ba8b0099cb16f467250eb88c614343008c6a9f570f747d54e6b85e22faa6edc33b21d20a6c7358ddb18ea43aa851c081005d179e2f385df0bb20cac1a88ed522fa428c31051e5833e021c0d151e3a31e22ba8f0c03f007a0b524dac9ab13690b5e168909b05ad30be2978c2e994f084c19d8ca695ef2bdc0ba8b5a800b00140e251df82a239c42f384e8a3bb0f2c1d751db9aae0c0a2cac5950819384e69b8e129913447c6448eca922f0d5448b51d986ae0d5441e4b11987a05ec58851d786aa1cc28eacce90c81474e289916a8bc3190431f85770bc145ae6ec8c6899c314446974c958c2e0a4464a8ce0a2a3) (ReplayFast.packedGroup 6 0xcdc2d2803d054e00c430183551c1615ac8e1914b1a3e15d414584ed23c20bbc1bd827f04fa3e9c23c8477071e04fc0ef80450e290186301832b0a7500f60d380150a9a14dc2fc803d00c21f443e98603051a1f648668775218e1f7a031cc650c8101862a687bb0f361de43bb87751b261c14364878f00c6018403280670f120054301859b034e17e429b8617051a0bc48e082b708e6152215bc59b056e0c9439d827b21e51e6e00a877fa18e1e3a39dc5b70b9d1afe3ba90cd105500f635f83330a9a070c39d81a70bf214dc00a861700c600f401f804100ca0bf43ff860305e2390c58c8473171d1cee11080150c72018401f806505020a245c58b8713c62e2235fc06300c2019403387888a9b069c00a86bf0fde466c2a687f30fe21f442fa85b71efd1afe00a803b007e1e6c35f87db1066083c2db873b106a0e8c2d78325049a09ec80487fc8e77005439d8f048d7f069c2fe80152336157c2a6877f0fba1f846d586be8f4f00548cd8797106d1e6e01f80410f361e7e2d485508f37005441990b10ff91e5e2db8d088a9b00fc0208e32856b319c6c7854c834f0ad43cd879f034e1e5a3cfc03f18e61ff23cbc79b056a1e7c3cb88328f3f00fc020879f0f4e20d471987e08f4f00542ce87970fb6431c3ba865f1e0a1fbc5318f4110191e7e00a859f0b6e180c1aa8f528f2f00fc639477f807e010441985510b561f7a2ccc0451b090ad63cb82b51c4a069c3e042b5802a1fdc3bf87f70f2e1ddc3ba86c90db20ad43eb87a70f3e201215ac2b5239e207215ac7330b32070c14685fb06660ad23d3ca6514c620747c787e68f3f005401d803f0e661f5c107881b0b6e166c769881d074616bc1a08325049a1f9c13d90088f2f1e5c00a879f0c06010401e8ff50ec6318c3e485b70f4e18ea3e4c0150c061d8c6318823105a14043e447a78f4e208427d881e8f930d5431f47a78a021434412479f808200f47fa876318c600543fc87ff0b6e36843fd47978ec6318c00a87f70eff180c40d835519ed16663f388050b32369239dc76318c6431c3fe45998fce0cf440243ad83863d420d3c0610076010403384f10b5a29fa00dca7d082900563d380150f91005e29b8d80802b17243bf836720f644cc88e86570f820184033845b0036010401e8ff5075a11c400c8015104a205441485b908a2005c2c4820f22461f6441385f320a5005e414845100c600f400b80410b321fac3f481290ff620241a68b3516c630a461581a701c63c3a2ccc4510b7200ec01f85f71e0a414c3b587d90e0a174413d8d20802b006427a8041007a3fd43cb879f04321f543f48014803316642d0859d224620ca00ac017002a006400d87e50bee1cec40b8f8710451fa610c806100ca0a6c53190c50512063c13a473b8f2e1e7c78287630eda34dc33087e91042204c2288f5d08ba1cea3f4c06100ce116c01d804108c6139c27483d9029e10442d8831e8fcb1fb43f287e90fc7118c7ae47d580c6018401e803f00ca019c1928335190e1e223cfc0411016200c40788070b3a118c7c38f5d0bee17cc3ea87e31c6a20323cbc03f18e61e5c390876d1c4a3d042ce88328f2f1e7c8d387969ed3118c79ec59d1eb93c962ce86249e3b35442bf91de892317bc2484eef9ce60d0a74ac32b230d396e2f7848e8f4f1e9c3e44d698bea16746e047a78f4e1e6a394c59d0e511e9e031806100ce1e9c3bf911b20f644cc271879f0cae1e5c22d84c90f7613cc896477f8f4e06943bf4d218b62093253fc415081e29f61f2845a94f30cf46d2472989fe1ca2538c80d23362042533c7fd23362002532c33f0745298e19d8da48d8b01dc05f8f1c8b470ebc262432d8b460cb436246bf8b3a34821d1c20f0b5e3f8202bc37f00ae409435f84711dde0e8a529c0d714a529560ad82a32189294e1e390548d1f3cf43478ffe88ff11fc2f84a5189f6228a527d1c3114508d611a8e1c948f180c4434a218076150c2a08a4e93f317ac4fc84c0942b10c478649f9878e3f323d6c7ad13f227c47e949f98f5a033c4fc8e5b1ed229c412e836f14f127de21689f693f327c43d649f78a7e150480b49f187aa35ca3d8c37f07450bb617681188f5b033406789f114a2100452a41398f6204e43d68a670e6a183c54b494d818e3bac74a90428f87080c03a47bf877635123d8c1390f5a14f41e78a7c8f5b04e41e8853f0a7a359409c83d10a7a14fc6f3894d02723f541fd853d0a820f442038fd3209612246b4858b0b2614fc3d68a87142a27e45328a4714a600d40f880470f622a2c79283bb1502336c21d82728f6323ac50f88f08f5b04e47ea83fb0a7a1efc50f88eb0f5a1ec23dfc5410a7a04e47ea83d11ad20fec47887bf0f6314c452847ad82723f541fd853d0a82101c7e9904b0a7e1ec447587ad151614c453189f703e23c941de84cb14fe235466d843b0976147c5018a2102ea212a3dfc1391faa0fec29e854107a2101c7e98d69209614fc3e187bf11e22a2c2988a6313ee07c479283bd099629fc46d8cdb087612ec28f8a03144205d44284de982d637a2792c1391faa0fec23884891fc6284c3338d79012e002479250a38cce35e48214ff182d63de27ecc0e51e4929160268a449fab04e41e88fc1040a080c39a4f7d82de03124f8c0cd018e27c2336c49f0cd929be09f813d14c92986537837514c1)))) (q (q (ReplayFast.packedGroup 6 0x24e427b89309257140427d892a95832c344088ac0989f14bc2968c4e8da716242c186d29357180c17449a9935626a26c4c02b005a0a926c3d02d2062059a63fcb5102ea2b924dac07300de138a4d4c9a9136a276a554c2671552165a5f0c29b067a31fa5c9c56d0bb2139a595cb9317c20abc595472d968a3aa462c435d86ba14240a8872c83a70a740e94d8588c2427a6c0c28f064e0c0a6b6c6571b4535ae03482fc863b0a8c0ad831c9acf0d54301832b0522201e4038ed51ac71d8c7a04d3f8bfa0a3c8fa46d7866e082436b4d2f83fe081416a4d29851e005a691c2c903a13486108907487a30f441c1839c9a3f01e40a94d0d840207f41244d07846e3bfa681c135077a127c2694a6d826a29b2666c0cb20851fe619787f88e5716e4228872a8ae315d42b89166998b229c19888f68cf719ec82245bb81ce06040aa42ed8a7a17c2052cc8709f63832007c4fb0b75002e0f4800f0d020294004800b05d9330e0a58487208d32d6073849b0fb1327605f91051021325e0cf8ec70339190e3018c870e4213ec30b846109ce15d42bc864323821dd264ac4af0a49321e27d877b0b77320c2dd88fb0c8216cc35e84fb0b76320c47d8d2f0c7e1cc43008981130a1e9c48a45bb8b7647ca63ec2090b6e0a048ac90d098d714b45ec4b2198fa40f2395c5330e561732014c10b0052074258ec5a90b2e33e410f90ef005d2a760198037007200d45908a9d080e2c72632c1fd05f93186195835119ea1dd436c865f0c46176c63046c18c7a1b0440449bb86aa26ea615c75f1a0e3332614c27b1d9d0b8e17184a6948b189466f91a68307039c0c1815285ef0b8475240c9819207a46c382f6802b00545224bf7802a35b24adc01512b52f4e00a905c971f00548d14b89802a45825c3c0151cd10ea600a83a896c7005483c4b57802a41fa59ac0151ad526be00a89ae963300547104ad7802a387a53fc0151e9129f600a8e5e94f300546e54389802a0e22538c0151b99299e00a8dce94cb00546e34a63802a358a512c0151a45278e00a8d0c921300546944907802a340a41bc015198520d600a8cb4805f00540174075802a01d2336c1350cd920ce55c8227173120b62f5918302711d5629b85fb051a1d5230fc56f0aee475430f482b82f6359a414c4f71f0d1efe02487be904f186470a482582963c1a33ac5ef0ce9208e2fa91d2904317d46e0481f8bea45aa406c5f310191e9e28f87a6903b0f547e0432d84120cb240dc5a11da5205e2d28a24870b16341c2400d825e00323e0c0d70f811ec61dc87b08f270a6c3c940b787da02da40ac46b22f1204e23591fc902302fc8db480f8c3642da406c6151c99202e8398cc49013167c7b2480786aa42d2402c03920491bae27d8c6a84573e842978d7f0fa10036071810080071bac33b80970006003411548038ab60e1a400c23d21191efe06787be8fff24241958337120d1ff63fe8c4102f62c523fec17f02fa2c1a3fdc37117d51fe632f86d9051e3d142b783028fef0cfc83b47f582de2b5a3f9c16d16dd1fc61f290908fdb11943f647ef88ca135c24647ed80a2013426b84c08fd72f4c1bc8bf68fd3052c78447e7887a10dc2cb4127832e049a3f2c4b11c891d466ac87508fc3035c22d46d5802a1b523efc28904423c7a3eec4a11fdd11fe0a5847f1e0d1f6e01990a28fb305b408d47d781823b8a3eac335066e21520fbc1f70e6d1f4e0a48dfa8fa305f40d547c9806602fc32e47c387fa100424947c1885a02ea3ddc43b1db11bee2328d948aa7154c37d84228f5f02e42e583611be11e9e00a85cb075615748cb91f103c2348c6e5812309891e8e06390428f3f00546b18d3e8f37009c01581668f270cec168478f86f246aa3c2c3c107211dfe04381668e2b05148d946f1831237aa35fc135023502de10d80b7012115ae2b686248a9b092412781b703a914ee69b8c8b193913b600a87c288f3005464b4473802a01346c643a385be3fa215bc5f51bb24352115c039077e37d20efcbc7155a08ac5c541a78c6216bc1a140658bf639ba020c32922e500fe6c481aa807b0abc591403b851a005a018c74319d245ea00cc7790e0a3d5a00ac1a7002a010401e80311c6a298c0328019100220dc41a88110c06431c29b85f905221afa00cc03d0062298c0d380150bea006401d880f215e1ffa01dc031002a083c0d3803b0ec6318c3bf403b8bea00ec01f91ed064a3e5a032c031007a0d041d140318f0a00f40d38015006217e42fa8a6700ca077c5388a79053620dc8f082ef00cd077e01e8065002a299c1aa9173216a16dc3a387a71065019619283291b4a29c2018c785007a00540ef829b0fea00c419487928063077c032878503be0a2c01e829b056e1e3c018919b034e00543019173218e20343ba8537219a202215bc03d002a0adc8b987fe80cb00f400a85b7056e01943ff42b78536203a032c0150c0616dc14581a700ca1772018c031002a2004408832922e616dc41b41df802a1e14018803d16ae1e3c3018325034e1f048cd8a790f5e1e4c29b8209192a11843d1406786aa0a0463290c680cb1184414403180620cdc00a87fb06aa415c414403180ca0cdc00a80310ffa0d5482b883280cb00fc020879e8063385c00a876b0e0a00c43cb87fe8063069c00a8f3f08c2385c3b786630ec634dc3b486d10de2) (q (ReplayFast.packedGroup 6 0x3d3e579817516b1313e0b68b58905720ac583817516d11b8e62786e29dfb3bf44fa4ecf819e3b3a4edc04b13b53d265b987a315593d1664e84511dcd2b660d789a295ab2b5456c817b02ee2b3278fd1310cb13c3e65f90849e132bcc7738aac9dd307ec10082d89557031c0678aaa9dc728946474a9b818e033c0608a9a962f04f40988b169da7012c06980749d9f03045864af18182033c578480f8c12203a2eac7050ba717542b485d29d2f01e474b43a987520e2a058c0b101bd3ace13d83771b891af62e286bc9d472dfc0b68b6a9d330de45ff4e7b9dd240f2336c0450cd908a61ac822894ff278c53f43918a0213dc4744007826e3bac7ec868d000e1bbc1c84599808a00d42cc865d08e21a4c27184950eb1397e3ac8ea31ded1a461df86909ca70b1423f46858d0a1ec2163c2c70be12e3615682b1171936ae65185a90109356e729802e9a4b11840524b099d6621c4194885495b32d340ba8ae095ab05c40b7816d15a919ee1c5805916ae086c04844d582de05b40b98ad8802320ec0d2887a8013135423a8009002219ea528c5af051124e6579841d17a920ce625841f08362c22404c1bf14f108960f781f11715000e1df800283bf077c11288328e2f1c5c803880909e2232a404c717214223bc44b86571206180c40488bd19122392404c7170f7a294238bc8ef10121c5c2d5889710d2213c47287331aae1df48a9907b1205202638b85ab051621a410483291b2e232c6d588e48e2f16ac1b68657112e21a447789030e6631bc6ad46c18b560db440487170d82225c43487331aae1df46ad88ee8d831c5c40481c10b561b0438b829d23d624e440487750db2343c3bc87050e2e0b0c0e085ab20ee13c433285b70b56218c42e886108c213ec273857f0ada353c1bb85ce92731c5c40481c10b563e44360c5b710ae082419486c08e2f20241b68d2511221c5c3ba800f111d1c5e6928897039e224c2cd81c10e2e24e42eb854a92731c5c0e78d251126225c404836d19ee1de438289389a4b0db42d58809039e401c14586031cbe23bc47a85371ab61dd427888cb1a4a23926adc7bd1ab639ec68e85010a0a213c47d88d90f4e22f272fc8090c0616ac0e790071f221de43ba8d930e0a24e447586030bda13c446488e119123ccc45c4939a00e0a2c29b84f11272237c69288c69273166c0e085ed1272465479988b09a4b17e4866493189f62342404c809113624c432b90a094a32d8c7a549319012225c0e085ab06da0a2c42b820906524662404c2c3038216ac4048a510cae326c4984a51920619944364809a142195c48181cf11f2166c47987cd200e16ac30d829d053e17b414589e309e2233c47484610bf23c446fd8f4b0b6623fc4608e5708a24642332c20906521ccc33288088b570a6c2d588ad114a349432b88af11560a6c1b6888714a21dd468787790e0a16ac45685ed0f2e21641a08f6f1146227c8ab8f331139349614d85ab115a365c72f829b114616ac456889f1a4a184c15e8da29a4b22946e184f5098e349444e911f1a6e1c9c29984511155349669288a49cbf0a6c45188a506da22bc27d8c870e423a6444f846109ce15e472f4e99853616ac6cb88ac9cbf0db464387210536221c52887750c0616ac45687950516455c866889d0bf2368c2d685cb114e0b0c72f45ab853616ac4524e71872a00ba2d5c29b06da221c2d588af14a21dd432f87790e0a22ac2db8e7094a31cc473d8501107e29444504e718b3a1d14712862510b2229c1928f4e9a4b352469245ab853622942d583671a4939a641f8e4d9ef622aa2d5c29b1146221c14585c91c9a44c488d889d114222941ee860908c61d344068721114e1db42d5874510b116ae14d87950b56073c72f4e4d8536229414d8d25834a20fa1b6c29b1c9a22ac4438e2106960d544579131223a446c83d889d114613d445088a508c60db432b88ac86db11442dc859d1eba35841b68d2494a3446c52888ae9c9b38841a58e4d2262446c7388e69069a0cac444888d112e22447b4888e9ce338847268e6f8cae41ea734c34d1131397e14e829f0bda278c7cc859704362d5a726c34d06a2226a710ce21069e0d3441e4e21853620fc1a988869c3f1e5419887c49c2b0cc410485a523ee0c0a707c4fb23ae180c3aa87749c1b278c67c479f8bda1e7a705ce6d19be3a626fdc5c51ce52fde0258bf6846f08dc0dbc1b703a129b607383c314d9122e2f7848a9beb16442c584429afb04fc6be43d18a9e40842f8846507a137c60da825b009e153c66589e30461376607990bc98f3038c80f4b49826204fc2524add95ba05d45a44b9b899247242808c78966f2e6c5f782af166d2b8e2e591b883c706ec0f143b182da05d45714387870e36241d84dcf8b0a18c26e6c8d30a1a237a6e5c19b033e02e42924b418c06215a4edc0d500e925de77c897693a72124495c8a502a2237a28cc92b0a3224fc4e9850f13b52ac659e853116812a9e2a78f6295432a8455882af154d371e1f285c3088536ae27e8151227239c26d2c04f03f201d26cacfb31ec1363e2fc91509b1b31e464141b98372075a4e7cef90be225de7078166926717e42fe89768a33273c28c8932939f14548ae451ba02a145428d88b48dc71b8c62a475d852208243ae49398bf2152a498c29d23d524ae49585090a0613f44e7492b9256) (ReplayFast.packedGroup 6 0x91e120908c8473103c2d68df308260f9c1ce41d3a032216419b88ac8303214442388431ad22102099c60b0266324c0c083d32432138c6a485c707ca05340a581d308022a5c77f8e1d180e2d146838239048e2e5c00841d3826606041e984e3029a182c64992191a9226d423e8133205a06041e984e30296324c90c84312036074c3058d4922ca05341f285c7083232e44da84f508fe34547998347068616b4318859707f6081c13184170aa207048a1845d20e62b74140886110b21dcc42b447f9ada13cc1d88eb31e11110e2d882390b2d06060999079192626d4221814d17a611fc0c087f10a4d11fe0998443029a138c1e79079081e13cc2d691370a4d110e099860b0b9241e47228c93136a11f4851844303022b9c23f85ad0a4e02147998ca288ff149c2798f3320a9110e3058133136a324c83c847d214617243278d15088616b42938f0f07ca424468b841088fb29a41448f330a4d110e099860b136a428c68a90790a4e13cc79987f320e9100e1b88bba870f2fd43488b7484872a7c5d241d38bda17ac5334181a1463cd2099d0790a4e0f942e3860b026612140c08429086211640e984030486041c54b8ef3090e0e1c02e804f082d0e1e77f80851c3a08445934243890a13846ee860b152d074e242848709c2137c1218fe10b1216a46ee80f108fe024414e8b271b4a017420b4181890a121c27084df07ca171c20790210b2a404422180511982380c1394133892241e4293860b026610a421883871c8a1ffc22c83e50b8e365c0e985ed161a0a7c14e829b016e3ccc73887870f02387c0c041d389c2137c23e809103a51b7e3c081a50f55074e6d28d2f03a615746648596870f41e42938133086210a4270845907ca171c3058d971c8a0e1c3ff86df0d720bf40fe8d0d1a2a2c240c081de8fff11641f285c70802100c41680851e22328a36fc5c709c2137c3058da50aba365c1f28e45070e345436f847d04e629a41018f3305111b7e2f685ef1e660084584908688fb16242c9847d0be211ec1214387868a0d242d88cc720d6074e36f89068267138426f90790a4e0f942e3860b1b2e04cc0e98387054e39146bb8a93088601447018ae715e23aac79987ff16022ccc5bc8efd14193aae56b8eaa870f41e40e98e451aee18441c34d7780963cd403f8906870f182c83c85270266137c549838683a704cc27084df092241e429383e50b8e3f4c2f68fc1206235dc77482550b2e16a430881d29aef02c430882d903fe40dc6bb80749f8316c47e08483082140c630890791fa617b409984e109be149c305838713b6345479990ae870f0f942e384431a2a0e1c799855f1ec642ca099c49120f2149c2e3860b1b2e2c34818860b0c2204ca82ad05517b904ce7e98d9702664232818cd1506892c361f285c70bda0c347888346892341e481843f78b62093a099c24504720b542f6840b07ee1242005cbd7175e2ffc5b58b0d018604cc005418196022d840c08b78a16b017427647f3a1463af43f94b7f961a2dfc0c08b6a9b8b3acc6e28375177542ce5848da9002142be5848dc49c07036427641df83be20e25bece0316fa05dc5a94e0382e2380a84fcd5d04d21572573d09f15ce05d45a950a38a7e14f490e4a9f808e2a7c5568bd117762dcc0f586909c1307fc704509f82de05b456d4add95ba05bc0b68ad0a11b34541a350859d322f5a7a9c3791651313e6278b728fe71fcc5c14f0f886e3c3a5a7cf5315ef0de457b47f586f2301a1d8cb4f07621fd2818c60b22c9008603a90310ace008415282eca0ff0c7c1a350798c1641ea7e9cfd308f6120c33485f085870b0c70450758ffe0d1c8808838a0e720fc41c86651079419e1f28d3aa0c30f4c271480b881e3c8c1f283cf10160e0421f502582664092728d2271ca138c6207802707d238c2048c3e9012122ee2da85b9117541768f28167033d10362c2859108193f862c28fe083a7074c16950578faa21ac1998882a0ab0a0441c4e7193c639c459349778bda25da7e9c82d1fa5356e7ce831d1ab5074e0e982d8a0a70c441a350479a720d1a483c5ed0bd6241a822cb5705a540b602f805b09c5091e16982d90bda091a812c2e100153da60a58eec969f0ec45a742439ed2103a119c24304652afe55f86c5161529162ce832b148937d623f82c51f99276e10189da95272a4c6fa5021813a027c833501f850a01d280bc4510f313f8e2c2859304a13f862c884149ca7394c6ee4fd99df20c448aa4ef38a7a121c2a8814b01e23bcc23f4e49810203b40b345878b0e39222c7c5830b1d3f561e483b29fa711f42074fcd829637727e0c5b108253e8606f902c979b0de41b88bcc965b080c86549bd8b6e26f2123c24720c114d62c38534964f00bc484838a963f2c7c5938b2d055e2e527ccc14720752c7e59382ad05562c7a7cbc59d1eee2e462fb91ec964f2e4459382b117c53e3e2d390c8953f00d401c8033153d3e1e7868cd2955703345554f6987a6006a6cdc4af0ab92ed65da83ae8b2b16242ca490781fa241a5dac5411b352b3e0228ace959b05f456647c98f922f8c1bb8bb496ab01145aa4af1819a2bc26f2c5c91bc93d960b6817702f22dea58bc137162d3d8618685f08f930dd41bc8bbe81531f2433e80a896ab01240238b54959f011c0218ace9eaf08641b182789ea72bcc5b9818116b1))) (q (q (ReplayFast.packedGroup 6 0xb0a10bc611162e05ac30583d7019a2d6c10b8e9905063d4c5fa84530b31085e0cc878e81fb067c0ce80d304da110a06fc49501be2d6455687d916e5037e5ad837915661f645ba40ad8d4e1aa43498d79015a418c6ba8ada815b2a8c3ac8aa480170f5c6f280ad00160ffc07e856701be435c2e2808c81bf3aac00580ad01fa379420083f107fe037a07ecde500160ffc7868eb31bca002c786860b0832017426b88250802184475580fd042d037e30884dd17ee182c5a7860b0c220f5c2b38f090832037c257852b1aba170420b82630b2d037e70c90131b7502c626a8c7f02f22b32005c4dd07ae002c18784dd236602b41eb800b0ace182c26e80df14ce2b9c257804b1da601d4058852b0b82427a06fc0ad07ae002c2b38de50c22182c26e80df1da6090c2578dc70a5635742e0840b04c6105a121ce191c3640546dd40df87ae002c308860b09ba205406f400b9d56002c121808121ad090e6f2800b09ae1844305824304ce12bc3f8883284cf370c6838dba84872c34279400b8c16002c38c800b1bca135c41280ad080a184430584d71d46299c25782428017379426b88250c2207fc54e81f90ac20794056860b07ae099c005901f21ae11ac013808f1e5a1044222862f075e36da005cb170015099e26b882504cd101604390d684cf184430580df092a182c3088de5015a01ac045826703fe135c21e84f3007a18bc2d1841084cf135c279846b0c5e1042045c3e50115002e5678ae71556002c10b844f08a24162121ca6703fe2a740fc806b16fa090c202904b004e02ec13387e684872d5458b82428b473944133878e861f435c040830e815b3aac056856507ae13742d48de5080e15441228fc70136435c2008ed307f2184430585a310672b9c06f45a3a12212bc88740ad9d56159430584dd0b462fdc0568719906612a45b18ae6815b168c22580ad09ae131c42188491082211c325c4f90e31168e1eb855f015a16a42b286110c16137418780df16fa2b9c5338c4f04ce012c25484af1a462df42d1864b0be2165c53181a506f224ac5ba430fa1ae021c7d040df909221042289084815b1594308860b09ba0f5c0568bf708b201d43c08af71e9d02b6305900b0b52159426e83d7015a037c5738b7d14ce1f9c187836881bf159440a40ad89ba0f5c80f8b8f1df2037c0568160902b1e040588074842f2b9c78440fd87f620541ff83e5084e02247998e2b042e29e40178343053e03f2784cbcd1e11409e81e8af29b6f36dc2794d758d4e1aa43498d79204e046a3ecc0e71aea1f62810cd790f45407e2548b629fc304c40738d7502353ea629781589e9b039c3ec4f459b1611024ecc9d9128d059631681649a0f1f4468348339066473278ec4311a1908e66cb8239081d3c6e78d88b70a26237a78dc4fd0a0e22d23e8c7d111e6145446f47d189fa142447440cb81821f42001c0cb000508ae067822a9dd304dc774449182b61242787c619223129461018a508ebb0d643ae4cb5827e32d23e9c0ef0fa51f6609887d89dfb16748ca4d2387ce457a0fec1fd1a4520561f5881487130c641c44001826a00022a9c5bd0aa51f6e06387da9de713f478e4e9d8bee3a72774c0c7220d374e589816f17052c461d8816316c60c442548b1102fe05e45b24d07908e214c27d88489397272c0bd817715a1168e29585a283032104423884909f206025b1ce6702c50c562208d07088a01445b141698cb23be40b48311062a334432a4d698c16374a01ecb8b1ad200f45dd4443810a110a755c4dd2365388622584c7096214ac66884311c420da456a8eaa9d670f9471581629d57211c424885309f621246c688529bcb18446f24b5b86f22d6a0ddc04d032606ec224858b0be1387e28f8441096606726bacd750f4511ae8728fad08d61312701c60310dd37ce88d86589b9b066c25881a09747311c62e495b968e2e8c604441f96422c4c62e841f18a520263c78dcc862f057418b831512b620242f84b21958e2d145898b2116dd3796305914696432c843ac4dcd97ae24e47844d9f97be3c6c7844d77979e2d6416f8bba88071e3c2018bce9ad32d646f78b229a93157c87783ae9a1b035c90c4487867e121a683c4411b3e33ee2c8858b0889121e24381669993147c2204cc781f23342625c31512b617c2623cc471896230427d88b4989713e428288e8988f23cc45b851111bd2ffe2e28fd897eb3ea41bc87d716e916ee03e85ba90173c4c4054bcd9f520de47738ab2975f3be4040906f067e059a5d1c2af1745110e2218ca296ff2c547738ac884730f3c11c4b539e9a152a594c1371e892c9e5e68bb906e62fc2586ced920222bc61f28f4a8b1333dc67d873a8b07160c2c48270953f306c1ba8bfc92630a1c80f41bb8b96422c77181bb04e50e4649888f307222372498cdcd072224c2360c2d90d820b4a152d02f054a06f41254a938b36167c4324a6794ce05b40b98b70906705f40bc8ada905b20cc6238c4a80172dfc416800a834f069c1a24a698b3a33f48f64387826e04f4594424384860de414183871565299e5a98179170904ce099860b1b85241e2a88d64905b2dac5d782e117fd1ffe0db85968fe72d640bb8bce8d23301c1b88c3e8b2b481c010449182ba0a840174487860a3be2099d0790266182c68a816288ff17dc4144383870611ba23ecd5d1bc9) (ReplayFast.packedGroup 6 0x4204153836d16d22fcc59d82f717590606733830d033505a61e783f5073a40143cd8dcc811f023c056cd6900a1023e005820309ba136c028862d13b6394c0b2808f067a42847eb8dc3015a06040b18eab04cd02b6028862d0016023c8508dc309ba136c1018fd713b618bc0b2816b02d2362c41680ac82d3097c12181691fb20fd46b2819d0aa212b48a1408f80a218b46e180510c5a002c10184dd09b6276c3178165048e095c0478d6505063a1c7eb8d4903750a0e028800b09ba136c31689db04ae394c0b2834302c60904498804d04cf2b54202408f8b8a1af4498834304321e7c2cb8323011e435a12bc1a31b9a434c2568c4b139d091e028800b09ba136c4ed862f030205a46b2836104860d0c1fa823b1c65060600584dd09b6014431689db02ca125471b8eab016240545c28c5516e22c545188ecf08a23fba0b4c16909660e1a0b4cbff033902ce8318ee51021014626b80b3001601440c084a9087a10dc1198168830302cc00581650b960f9421f8233095605a2028c0b300a2410432c800b02ca12540c084a9096212bc0b4882b09e609044128282830302cc0058165088212ac0b4824109e6202a028c0b302ca002c028825d0cb2192418a844109560602028c00b04ba02cc00580510832059424a8247095212c40b48e3709e609044128ae71641091e20c8495048e110427984b316262dbc5188b8280a302cc0b2800b0a3e014412b8f4480a3002c12e805084af0354025831680a3002c12b80b30a3e05946648e1f00a20f244fe9053062a099c26c893084cf02cc0b28cc90966387c28f849509e63da413343158cb2191c18a426782d6107a12bc24106c20d1a123c311197e19341b440b389ae02ca0c0cf61068905a61a48e27068d02ce00580b309e6091c32c84db09ba05a425484b10c922d8c0c08b110096095c498907e82d3091c32c84f3001602cc2e481690caa097420b8180848f002c0598247096214ac71e84f304ba38dc1d88180848f13cc00580b302ca099c32682471e25099e32c826718ba484c4d8416989b6059400591b51c6205a220bc6491d5602c2202c52b202a315458a8ac916522d1a059c1650016101412e80b322360284279840f2362196434844059be605ac0b2800b092a13cc20284171b16209420e84b1050510768a081bc882f46d46e6440580160594279816b06c20d1c1208285050e2b1c5898a9b0fbd0e1e12f82590ab90c5e26d84dd09d90c3e28f8f4485072c4c6248c53083a2c82133d01518b909562ce8cff1e4906f62798ba283771ff4416901516fd059600583d315da0f940b285ad200a002c1e98aed07ca06f40b285ad0486410412a81bb095210bc6688b630466165c1898e21068506ee00583d315da0f940b281bb08f2014464742558a3e068a121c25504be165a0ddcf4b18bd06b626e8ef909da00740b34165837a002c1e98aed08960c940dd90410cb2099c0b284f51e3a20ac0d6416584ce002c0dd81bd064a0594025824282cb0f4c57690410cb220ac1f2828301ba112c0b241ad84f6131c0d68947127a245c6c6424389ba11e20b2c1650cb209ec2638243042e1f3c4ec8b3506e23022141c3ab0b861122133c00b07a62bb40dd81bd0a3e458a0ddc00b07a62bb41f282670cb214740dd904684cf002c1e98aed04b2346c225827b098e099c12e84d720160d2c19284f31c6e374c121426780160f4c576851f037a321400583d315da3ccc829424382ca085c4ec89471b1a24f210bc59d19fa3c920dec00b07a62bb425684b1096617c479b867507ca12c425991968377402c3238232835b1674312876b0eda1c1433085d10a6616dc49f41658b6e16d44a0400b9bca059400583d71e8d037e59e8ac114462daa05ac2a1053a0d0a056cc4716fd00f62908e18801700f425680ad050602b4005803d095a17c41218de50802048c2598feb095a0134308860b080e0fe41c580b50326404403f8221005e06b43c78b7316462eec3478b8a816b12cc2588441042d02b6308860b001600f405681890f1e02b4005803d0c16061c25984b102d6367a056c00b016a373401e84b31bca3fac25884ad0c22182c26b83d7024605ac05683ff07e20fec27985f104ce17c409181bb1e1a037c22d40ad870e20b45e680ac816b1844305800b007a064c09184b31bca3fac25884ad009a135c279862f0be20c3c1f883fb1a1a109c1c580b5037a00ba187c38702d61e3c056426783fe099c74382c284cf450c81740ad97ae2dcc5ef8fa9155900f601e80ad198e099a141ce670505099e056803d0016099c0d183110507020487c42679bca02b401e8611206a002c0b5860b09ba0f5c0258ed3031a034c0f281ff03f20c5c5d78345054e1e3c5ac8b23177635dc071869a815b184401e800b0c1602b40c8840281fb19f440840ad815a18446f2803d0016182c07e82179b76370c62340fd82d6184430584191e120f5c26e84591b4a0ffc0258bf7086607fc18b912e815b00f4005861102d6182c05684af0322063c40440ad8c22379481a860b15562c5c0b58495015a2d645eb8aad17be35d407e40ad95562c5c0b584950f1e06340568dbb1d3203f629781aa81bf0c342a885670b8a39cc33d8342807b379426b88250016184430584dd092a13cc31780df08020fe407e8cd1048605ac308860b042e00f2121c1ff048a)) (q (ReplayFast.packedGroup 6 0x2056182881490673424431482ba1d6237a40acf330a49202e30482910ead202619f8ea68fbf076c40c47cf8b6e1d3e0a7874e8f83337c3a2478f9aae1dbc79247718a1626da33ac67515711d9e3fd8c108e5f0204243906e8e5b36bc475471b8e5e371238cc48518491bae2f786bc8187030c812417b82f62fa41bc8bc48daf05bc77346d39e4a39e449346cd8bd627fc09c466982720e3433446bd96320c8a07ecef701fa1a1a34dc531163d1a4603890888d1f080c669441f883e0cac19a890a84370ca47ee409184360242254c1f3095102a658180a9157519ee8a78bb706f22f22013c7c1004e416a0bdc37706ea2ee20b8c17b02e22c120bdcb7b02f62b92330c6611eca2d440bf8b4c8ceb05f4774466fa3fe2f1c1b78bce8cc305c40b68b668c9b1934605837117c919361b7837517d9191e620817716e1187e03b8e7a8bcf35fc75f45c395f23b9c55a45a385761b34310459981b616622cac595161d166670e8efe8b2b14c4585456b958a14b4561446b88d630f2276c6010c06223226cc59d0b3e21aa26ac019190512ae4a8833912c512a60db827288d714b461b4453986e14c4618444f91de21ec224d0b11121111642e888b10ea42c4465443d851e0c9c89e44378c3634a2217c5f523d9107e48f8327122510162d286d687630d446a087750db2197c70a42f985f60be218acc1f0a62306216bc2d70a5a14bc626430f842200ba16bcc510a62315a143cc590a5a31720e3c1c705ad0a0e2988c0084cf0f7438d866e83f743a40c88e22837b0cac47841bb865622920d6cb3917e20abc5ce41758a5e30f20b4c09d1ce102b65b78b831fc22b1a047cb4b02ea2b7a010c0ad011e00843058dce815b008426d808f0c5a3d1a047c43709ae008400584f3083e2922030c5090159008621b800b00423f2a028c6571a2900860288021067a135c005911b12060a0c4654021885e446c028802109ba135c00584c70cb2018411d833b09e61ae43968c0717420abc440406180a2008403083610f5e02e40fa8cd3061d018632c805109ae0d2481981bc80a3002c7e5911b062a0144047834100c1023e0478315001606ea047c00b1155014626b800b0cb2014420283250016196402883b10bea0c5413391cb1229014626b800b00a227244e3899513860c9418b405180160c9402889df13ba26642fa91cb1311014626b800b064a014428f83250016135c02884610042131c0d681fb0bea0c5427d86eb02d217fc225808f0da60a1a0fdc9eb133e46341a88c40835b002c1a5890103f60c52028c051035a27ac4cf89bf2156455a010c021086f002c477442f80163f2a213cd0f0cbe0e72010c0210016107e88d8fca883b107427e85071365107649a84f91245105e1b29140880b069449343b1834a250a1cec6251726188a1c3c60313750db60d1831103390c5e2f3835109f6003c855877509ce197c2b542f985f201d205acd110c461d8c69b8c630dd1008626b800b0042196405a833d062e240a05ac00b11de008432c862d0c1e002c18a806111ca1c5c27d8cd117b60de46024021862a008426b800b016a0cf418bc8cb11de0a0e4728881048f095c44b40b5801602d485088ef115606ee1a888e510d2225c0078c6f0e6506067098726816b002c477806189ae002c465800b11560d4447288810c86225a010c00b00423f2c4774021864a002c26b83150042271c4e289c31306338c8eb4021864a002c26b831500c213cc010898b06aa0d8461f4021864a002c26b831500c213cc010918d050640cc62e406180c2091c465406189e60604028851f00c2271462e40618a3e17d462e80b506a201840dd43158016240a17bc3511eb631bc00742878f4e23ea0ddc1bb1311008673c87631a6e318c677828700420b0e8eb8988850f17d423086eb223e180c4c0428393d627944e389dd12f6263c12bc3550c85091e12388e508c2095c133893b06a207ea133c99b034a247212bc9e7034a2512123ce81128506ee0dd81fb1ace262a0fdc4fb048d06ee4cd80b5048d014602889c9134e27144ca89c307ba179c85584e680a307ec12b8051035a0d4423081bb1325095e0fd85f504ae26644d980211cf216fc30f877084af06b412b8247133507ee0fd89de84af11840d681fb048e26dc8558d60848f1d9c11cc775001d07ee0d68461138206ee7c18e78835b06b427d8511136d06b64f384f9138100864ef802113ad02d64cd80b5134106064f589c7133e27748c684612156139c2bf85751eda263a0b4cd911cf105961c682b4816b13ec4cc40ad89f624d2028c99906b62622010c5051365002e02880210016136c26e8139071a16442c28f95216a2a32028c00b13e20086056800b0042059426d84dd13b6014425787f080a3002c028862f00420594047c3e5200a443a010c00b00a2008404781650b5a17248f486570471023e0058051011e008466884a9095e136c26e80b506820cfc10182870b2a24c205ac62d0c5e02d42e4864f04860e1c1fa8906804301440108d68816b07ec161402189ae002c05a8051067e023c29584db09ba276c0108dcd050e06b2010c00b016a023c028833f068212bc25484dd09b6080c1438387004102d6028808f19a212a4258800b0a56317c26d862d13b606041a1829f016a05ac6fa862f04061844144805913c63e5412181690abe) (ReplayFast.packedGroup 6 0x29bc09c853d11e223ac7a8854710c623c42d287a90a7e23b42f58325027200e42c9905902d636b483f80150c920342088c0050192392c49687ad0bd629bc2c98585049a04440d881b3020e288450185eb027200e4021866b0d02420c51741b18bd61eb400280c91c9624b40888a8b14de06c430941b3819229dc30941b18bd628bc53b847109ea18b419281390072164c2f6853f034a0d1417f83230696192406881b102ae1a8c33580491d761ed20d8c1390a7e003c64387750e42197c402839d1d7623f2088c2210192184c31680051c960c945378139007214f447888eb0f5216842f98f511a8a199c35686b102220a9c3c981c5114a06cc0d88627069e06aa088c0c914de1ea429e88eb11e217cc2d0853f11da0c9409c80390bda41646d683451d1e0342002c0c914de04e41c685930bda14f42c286cd02220b4c7e48a09000a20744f8840103ca092c42a887d10ea1e2c4f7838f0fb627a2002c0c91fb62594064827b0bda0b4c7e48a090d9a29bc110830503fa17ac09c80390f5a284c517849901ca040434686890d6a00140f78ff2800b001433341fd8a7a14fc4b7897112d225cc4ba85f9145104460648a050c2503260fe80c9203a044430689f114b20ddc53a40c98c1a2a5c30681fd022227b427289f1080211d402385850c663f8c2c985ed1465011e09c803914e628ac4fd89f3146e293452183c1044e011c064411183fa04440fdc669153207ec54587aa822304e41c685910b0a10443068110893328f42988a3a822307f46df84e50b2617b429e853f022223c447588ed0be623bc2da8475064230a42c985850496253a0fec4990c1a161454681fd0c6512663068a9683fb0c143668a190802150c31681fd13e21262206c139071a1032525c139071a16442c284f3060a19a47ca906e940b1b3453b4a03940614c45024a198c1a286251ac1971ef128666df86cd02720e3450c88c694670c840e949fb827e29ca496ca4b146607b451a45eb82720efc1e08a8680130efc004454186aa222a24cc139071a28644fd885c887f201453040158bd610fc00a8aef00fe12f467d91dc887f2a2c2c585910bd614fc2a084bf209210fc24c8ed9016224b20fdc0ed19623e9475081fb1c91285650a881c929f253c53a41118b0a0c1408882cb0c6511d61028a0a820b11d40824a8d8d9a13ca525ca33149529c655e8b9f044e2f3a536cc350a6230ea533c1911c6d292623a880492f713cc2d8897a8b0f163c124858719d60752047c08f02de05b45694a45801604ca0ecc90913b906de0db8cf103b10eae1d584c0946329c41914a23a37a1bec1e5847293ff356c0ae802e93fb157c66d49eb8c6627960108612905f033c82f431b905e0c6a4eec39b091d2766348810a81872d845808beb01862eaa4c7c3bd0782310a25ac4b5131d04466cb8110932b27644ca411182260444034904c823f3ebc8de811e88273c8c2098a630645276e1bc8bbc93b3119408f4757982e14b43ab4001808a00024e7c12105f9271e1208203235126fe4df8bc0938b137426d807493870d543018d831ed5266e5f18b5d177e266c57d49bf97ca2d7c57e80c317510aae5c68b1b05562c924ddc461070d26c60898fb721fd267e2988a6c9337030c5d349959f5e3ecc25f411f82260444754811e931f0f2c5da498d9f3a3c821e3c3c708b525ee2448410846b036411a840a87eb12341fa848e922f01ac6b5454d8b6215323ffcf6303fe16a43ff4833829a138a2aec33f0ab920ae2288b9a8eaf14c460d474f84f6174a35ecf7120cd18862d8840b049d084610881c91cc117460128023089e04422aecf4b1f3a2892285c6050c12263201dc609007509d62e2827487630d4469f40939dae174404983d9233d0b8e17c8612837f17140f0855c837b06f489988d3037a20ac45b81bf10660d943a741bf91de22dc3ab88ed11e2167446f850b07ba118c30c83650f560ec441088c711220b8c2fb85f310f623ac14d8e7d0d7a2c640a7815d09de242438f81cb0e7a245c0df42e387421814310876b0ed21cf438590f705c633923abc8b711be23c4477836511220ec43ab85f30abe23aa3abc6090a1616741ee84630c32157c47585370c421da43b187571a6e0a2c277814f1d1d20ae45b88d3105620ce47688df0e5b1cb43af482b837a0d9c0de8d5d0cae237c47788a5116e234c52288f08eab00a4249474f8cae3572396cd7b234d113e2d4897a876344fc711899c860f0bc474e41bd860e06f44a381bd11de23cc2db830711a621ec1c888df0762180431d877508c6185c448828d0eaa23ac3fb84f11282231a1d8c44f10c50c1e45281bd11a623cc0b588ef06a20e4446f846307620c1c43143b191be180467b87751a1e0c148d38f33116d06f60de882b11e6234c47785b70722237c8e387790e0a20cc3a790e8837b23c446988f3114a06f44318391076106f6452882b11e2234c479839111be06f41a88d411e7e1dd4463865f18ea1cb2415c8f110f617dc479882b11a5260e5648ac50c5a2ada4bdc39b2191251e19e90e092831ddc3ba8e5d104d24fe0fa8cd29277117c48345538742154a2bdc61b0af5069e0d38634922f076c672490b9b5e18842d288648ca7112c2e945238a463c7c32943078c0216dc31d87750db21ddc385820906a244ac63e830716920562483c5fd0879))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc17e8917152a333c7d88c5f06c639fc48c891b123a271c494481fa016097413d834b05fe194465f84f5126e244c30e841f052226e44938923103e24d24dcc6d30ec6322c181857704a924de6dc8ded08ca080417e8917199e317c1fa85e29227213c17f900b04f6244c309820104e60bf448b8a95199e29447d88c5f0c660904805849510821604494c45101bd244e20f8929124a24f4489893705e20dec871911e934b38642e08d9a920f03c46ca47f98d62184a032c33900c9160632b907b1091152629081bc8a7f04ac5b044efa23606f209cc1390a7d0c0628f89b909ea1fe446f88ef11d60d4464187750db2343c483861d060217642ed85f9134a139a180c59b0a6e45dc2a488b706a2320c3bc861b07ba16041a88c830eea343c463846109de27cc180454986a2320c3bc8d9309ae166c2788e05071a1522483c35119061dd432f890711e20cac8f649078be623c2410c45d0ae51fe63fc88de885f0cac21747f98ff2208447788b706a2320c3ba8d0f120e455c463490788ca135c2f884f1091a0b1483b4821a2ee23bc47888b7080a1674410886318ea231a3fcc8ef10f61fe48368c830eea27dc48388c693ef135c278839b1c09241e230890713e7180c44847f986a2320c3ba87f911e126e629088f2903f0cac634881f0e4615bc6ab8d4e934b15fc1ee8303134a46fc4dc49f1829e34924f7c6571d0d27b623284d70fde15cc26082c51f5d192e264864a88ef13dc2318d2b09923a9423b49e98cae45924cac59d105125fe24085728a1b17bc24082d2861f18046d0850d08c634ca10ac215061d25ee4bf88ae8cc322bc1a6889a82fb19840bf817c92eb0cdc40f460599360b248934553829e3aba113c6050aa506de6dc8205044d001600281b68fff00143ff4235800a08d24b9c0051e7518860028620858f00141634971800a45c20e3c005038d1666002859884870014121496f800a37d2221c005088525a60028b6292cb00147334233800a08ca4a7c0051e7124b6002912e906300147e64825800a383240ec0052285203e0028daa9007001455447e9800a37c23f3c00522a90f4600283d08f6b001458e47ad800a1f9a3d4c0051c5508c600282308f2700143f4478b800a209239ac00523d11c5600291ae8d9b001468c408d800a023235ac0051e651ac6002909a8d4b00147134085800a0212336c005200919a60028ddc8ccf001477c4627800a40aa087c005021d187e0028f068973001425c45f1800a3e2a2f6c0051e6917ae0028f288bc700147884597800a3cda2c9c0051d79102e002840a8b23001477f4389800a0e22078c00501e1162e0028cf88b0b00142cb4573800a17c22b8c0051b721c548de454786b622622a1c29b146114fe4a08c98887f0cac21f453d8c76352c30088d68a770d5444c42d98bae45ea0e7c1cf0c1a0b6216ac48105a9142e7ce89fe89cb369c74444998bc61daa23ac16f084910fe29d8d62881b26546d9439d81da3a7a1c7c005029237f42f84377800a389c6ee435986a2221a196c83b066a21420bec66102e63d945a6417182fa05fc0b8417d82e205cc0be8ae086470d4441f431799ea34743018894860b16dc2df88bc85a3462444f4273800a1c52113ca231b7104ae096812a817f02fc30f41fd88ce38e20fdc32b062d079e26d9148838b0ca463e41b38c02142a02bc03900ad06c630c8e0e807f04fc01f41579b7a04e62b9857082230f2c40140e9877a19b2068c359101d032643183291149011e06e83d316690056428832b107d0016002860b002a3f1200dc9b50511005630880058b16006c4f88005002a286c2c9881d03f209ca00dc01503f6001200ac005019204e41c685930bda161400a804705a63f240688a89103a0f544f8806b1952006a068c0c9008e17b41698fc91412164c2c280d1089627c4200824b0d9a04e41c6853d0a7e21f443f8875110221542fc883113d22a4c2da822716a5034600280c9008e1b345258fda808f005400280c914de184c09c838d0b0a2814544881d07aa01ac0f2801b143a1eb44fc8a2d15062a3c5248a16802b03242f6801505a63f24504887a802b00140648613140a0c9409c838d0bda161429f840d089620741ea806b1a5e006c86e88ed11de21ec18285b51f2e23c2002c0c9002a27c40028734802b1034002c5930bda161400a8321000a20744f8840103f207fc1278047019217b440e81ff05a22c22002c66901d203240688d730796005400285ed0a7a150c75a82d1136211c43d68a5d093204440f781e714810446537843f027103a60688965019200542c985ed06420344074853d060a3f8c0e088eb1ea223c2074c27b0bda14f429f85431d6a23ac47688a511de0b442cd85b510f6173c196920910c60c1447840d1802a03247ed4015800a03243098a6f0272164c2c2853f064a392c3168015089620744f8840100ba07943d6824d069203440d98471020e20145328a1513ee2a142968a8081a323c443188ed11de169475685b51eed005606486130c5a00142c8801512ca271c4bd401582720e342c885850822032430980050222392c49687ad14de404400a8a8b140617ac09c8039008619ac3408d450d4a13d43168593145e05bc03e8ebf068e41fc17f834b0c92055c0a980d1190e0f740748cac802b032430980050c5a0444725892d0f5a) (q (ReplayFast.packedGroup 6 0x5561fd91ac81ef028c000841908fa1492065cbd9018205ac29883c300e600fa03bcbd9027e14b406586ab0e2603dc1e1807681ef2f6409f852d17ba05ac5eb8401193a2ab203bc4d300e712540de404380860b72035cb23026e05ac34586971dd6440c7a6803308e2132415382f1092a2f645dd814d152a138a01bc14f014605ac52d8a5714021a0433f868b0d2e1a8403581db00e62d640cd81311e9a00cc1a58609006e2c8c77591031b0a16ea01bc0771776280433f8d7900d60dd45e380f7044a2e2c0398b5902d61a0434b803305b63d34304814f0146066c1a5819d09ea039c09886a100fa030402187d70b76054c1788463006d03de16781f3044209147ef8aac806f12543598037041619ac18184cb0db62f643858cc309460ee45e8407794021a0434b807316b23d3424a80e70262053c051819d00d61f5c308816b17b240045ea853117ae156c84c4073940219f4353807300ee065c5ef818517761f4c07b8bd9027e055207bc0f70ae506160c2854d17b1061633e86a7027a055629680ca80ef01cc0a780a30342100c07587d322de12dc2b9407394022c8c09b86810d16440c153806b00021cdc5dd8fff171633642af8ca080d7280433f86a10d021a2c03e80a3000205ac5d2826f06ce01cc591813701ca440c3eb815302aa0a9c1938bc700d62d640cb873717be2eec27b852d09f60bc45ec8021130d01ae0b58b23026e1a0434591030cfe1a840728153064e3bac2fe815508c21a5c52d8a571fd20b9c0358e4280e7028c1378ba5140219fc35086810d6601f4060816b00ee2eec03982c105960a9c1668bc717163adc0c28b5901ce0ca40a9418582d63e8c0cb849509721c545ef8bd517b214b40a0c3bd007d01de5d280a304de2804340869702d604f41ba87d7178e05045ac819700ee25bc143414185c200ca03bc1971fd631ac5ef40738292000417e406b8cfe1a84340868b02d6296c52b8b23026e039477591031ffe054c0aa8461064e47041a690f0806704c47604007a06a2f72000c1dd00022c8c37a803317b205040038b7302d606240c8818d16b22f7c579849b0a5a03043888c78800300cc5ec800716e60794037816b03ba06240c8818d16b22f7c5ee8af3093614b47768489018211c45e883c1000100ce37a82ef035e01cc0038b73031a2bcc060819117be00cc5ac86f517ba40d4591816b037a26d4238852f17ae100455680771fce061417884ff1bdd00ce0038b73006603cc778400780d6249c1e38af301821bd409e806b00662f5c1158bd703ca14bc2988bdf17ba2f6420384af17a226d41df8471090a001c591422b837a1254060807d04563fbc5ef84bb16b10f1e0359011078e0fe45ee43c78dea0bbc2f1826d08050b76200840717ae20bc5e8406b8dea0bbc0b58aad00f201ac09e87a302b219dc33986970d3e100c0c9819916b22f7c0738fcf09ee0552035caf3140e2ab401986f503ca01ac0b5813d0dae05643ed8419089a0f1c5eb41dd8dea06be177840280af012401c83b920b100ce5ee8057155a2f5402486f505de0794037813d018e00cc5eb83fb17a20ee440287db08e22dcc77691ad136a01ce0108dc48067031c0198bd5009205ac1dd87db1e4e2dcc33e80730dee40f4297854f15e501ce5ea89390836153a02bc401080e2f5c5e8805703fe2e2a02bcbd500720efc02486f503ca01bc0358073027a033c32e86711b4a2e940d7805703ba24e202bc049077e00e40f2865d0de620140378073207e1bdc02b91d083bb1bd40f289a303ba2d6416e8193179d1bd61028bba8bcf126c5b9854f831e2f7a2a6cfeb17b912b621887e088af12b408744558182179c06541b7836e283a1e2c07b03550ac633390fa844704fc03d8aad018e06ac35587131a062f54353867d078a0e0411184951c0e3fdc20c9026844704fc03d8aad018e35d40d541018d4e1aa434986890eb2414477b40bd819e03045eb8bf715e50266010866e80f724f405e8f4f16b205e45ef8c4f21262f5c4a1816b010e02ec3f9893714b6295c0d28929155a299c74f8bc701c203b45918101013201ec8564101817a313c7a78b5902f22f7c74f80ed16461fcc5338bc702d624a4556897521262f5c4a180870176011449b8d450d1a00341998caa81332f1c59180e3155a296c52b82b1020201ee34686790dea026422a8457012e088c2dc807b0e7d0ac60f28bc716460ac45c582a70c2246b42a7854d154d24a605e89291e9d24f605e8b5902f22f7c627893d0fe525d601985ed1559250e1e183bb077e2f645ea8bd1087612bc70340bd817a184c2cb8de8927b299c6e240bd82d61f9449e40bb817a033c05d843117ad24f60a3816b17be05cc6a98b72926f04c409b8b590afa2c8a49ac5ed15e524a60b585ec924f10045ee4835840a20d2492cc03055a2cfa491c5311805247e297852d17f1246e2f78fb10856348a48ccb8714fa244e1a589f09223180c731490f8b4a25d2486c3330faa220a10dc21b1a3d207e07382e50231107e046816084ab402c12a802109ba136c35c8aed0406107c4a18e6b1221107e805841f121a39ac49242038042326c101921d04b2269220fc41f121e0bc45f583350b0224f220fc4511e31095612a805b0d72184a12ac9132016207c13d83631232247448f841f0b720952489d00b04ba1254309881f0402) (ReplayFast.packedGroup 6 0x2f64000893700f61254010811b006e2f1a004c0010012031c060807280132f740038bd9001201ec0008485108500de04c8694801301ec59180e519ae2f740048bdf0a5e2f5c200894d155900265918eeb0d0e19f4349868d006a00040048bd700aa00dc03c807d00e724d45564037800e2f64000893700f600dc579852708762f543df806b00661f945ac406b85e601da02ac00717b201ec24a84b11cbe2d6201bc00717b201ec0008f7d014e2f5420c907c8013001c5ec83d3095a2804579400797ba01ec0008849001202ec003807f0a622f5c02a806a801301ec000800917ba10040694009806e00245ee4037806e3712004c00900e62f5a004caad01762c8c01b80070a6200243378bd10de2088c5ac4073800e02ec59184c700f601cc0658b5902aa397a065c0011bd501ce00084951bb201ca05dc03700f600040658b7301f21c6c05d40f981da000475040cb97ba000403d8849029e001c03f80370a622f5c065806b1b8a11c453d40cb800201ec01b8dc5059a100405dc24903bd02666bc86a1013101fe063807f15590266063821a80ff000403f4037800e0004065803700ff0304579807f017500de04c803700d5026606584710132131c03d8001235a0ff4069cbd70a62212204cc4c70131032e263807b00022ab40638037109214c45eb8bdd00d611c402a809993c2184a035c00100f621245ee853117ae131c421806b108a36e4232838f07f6123a035c00100f621242988bd716e6001c24a806b164615f4039cb59093e2f54214852680d7001c03d80011dd61a1c33e8527083210c475f8af280ab131c0aa4037829e001c27a807b000221244b4853108ba211c274871f0baa213a006c02715e5001e5ef852d00f62124000c00d15e601ac5eb8a53000e2f6401b8b59001a2bcc0008b73031e2f7c24d852d00aa2ab4063816b02822f52000c055155a4084000406b80aa00046bc8f49000e2f641e1853100aa2ab4063803716b20034579816b031e2f7c24d803e80ab001c5ec892717ae14c4039800717b200dc5ac816b00aa2dcc4cf892717ad0156035869d0e061a640038bd9006e2d640988045001a2bcc0c78bdd17be0b74296805509a501ae0068af3000e2f6401b8b5902d601ac04c86bf0eb23d346bb80e116462dcc65e8c710efe329c80840018d2a01ac5e7803716b202641728ba500021aa40038bd902620034579816b04ca09ac2c88bd7019e14c40d54099800e2f6401b8b5902620034579816b0066179c08e406b800e2f6401b8b59001a2bcc0c6819916e632d45ef40018d522ab40638001000e2f6401b8b5902620034579816b0356100c296819917bd000655680c70d2a1aa40038bd9006e2d64098800d15e600040b581ab0a5a2f7c0c7819916e62f3c337803300f20d34505806a800f00dc5ac8131001a2bcc0b5800701322f5c2978bdd17be063c0cc8b73179e039c0658695023235dc0698aad00f219bc1a68a3900d7060c03586a281a70034579800701322f5c2978bdf033200dc5ac818f16e6039c0b5813101961a5408c8d77179e207c5d280d3106d032e0068af30002032c0a580f907ae3b4a07ccd79001a2bcc003809917ae14bc5ef818f1e91032e3448d79001a2bcc003809917ae14bc5ef818f16e62c8c4fa82a70196333455640cb801a2bcc003809917ae14bc5ef8199179e0dc45dd814d00022a547694099800e0034579800117ee052c0a68403006e2d640068af3031a2dcc5ee8401155a1e8c0358676800f00dc5ac800d15e600040b5800717ae2fdc0a5814d16462eec04c83a3179e294c3ac819917aa12845ef409997761a4c35380cb018e0262065c03716b2003457983711cb22f3c0c68b72800f00dc5ac813102d6033c0038b2301961c443ac40cb806e2d640038b23019e003457980f9031a2f3c1b88bbb029a032c5ef813102d612845ea83c50792040207cc0cb17be00dc5ac80071646038c067816b16e63e9c66b8ffb0fba3fbc2388bd5092a0f2441982f11775032e0068af303322f3c1b880778c222eea003c0cf006e2d640068af3000e2f7c0c78b7300e63fba003c077000e2dca03bc14b006e2d64098816b00ee00dc5ac800d15e600040698ed317a60f3c5ea8bd1094240e42238f4c806f00dc591854d001a2bcc0ca8bdf030e2dcc0b58bd9027e14b403b8bd9001a2bcc0ca8bdf0a5a00dc59180d3032a06dc0de40bd819e031c5eb8099924e2ab201bc00d15e606545ef80ff006e033c0638bd7155a0ff404c8bd9235a14b43e188c6813300040a380bc806f00dc0068af3026e06545ef8193000205ac0d584030a5a14bc0a28bd917ee2f5a01bc13701fe0034579819517be061c5b9816b0d521a24775803717b246b42968bdd080e01de0ac8aac806f0034579819517be064c000814717ee2f5c29780990379003600680770c223712006c077004201dc01b8b73001a3e645ac400d806e2dcc03b8bdd02d600345ef80cb1dce2ab407c80fd09e6324c39740fd80ee2f7407bc47b0ae5032e01b8b73032203da006c115037a00dc5b9807717ba40d459180a302d613d4297836d17ae1004556800d0832108427f850517aa237470c8fd4801b40f405f868104421a2c1a182a7001901de01b8b7300ee2f7c0c8866f006e2dcc5ee80cb17ae1004556807717be06440c58b5902d6100c80e8b2301fa))) (q (q (ReplayFast.packedGroup 6 0x466025804d02322b5208ec059003e0074025804d00ba04043e687bd023a1e0409c835719061dd432f8f050f1a050456a815f1c461e1c144828113950506080811d06d2047466e87bd027204043e6811d0f020d5c64187750cbe3c143c680590096013402e90e90f0e0a241408adc827304743c081010f9a14543d2411d823a1e543d287bd0b3a04043e6804f0f5e344c3cc411d8f221ef408087cd218e1dd432f8f050f1a16dc202881b085e1e1c3d98c750f3904660b58cdc82030464027804b0b923d5c00f801d00960134080815f0f022b5432480b0823341ec36f410180b60164025804d00ba017c6c3913481fb16e48c240f989f23582069c65701a6193c0998a4504063712069c6570c25032e30e80b6817b0f9405e40c996ae15ca05ec5b10b0902ee10483310f1e0c0a05bc3670a45029e2d585f081331b743bc85e08127054427e8c9f1de61c843b68760810b16dc2cf8281041218f419481c50e8e024a03fc57d106212fa033c4f100cd01f604280b680cf3dbc03e85af09ae38ec0338343058a17c203ec4d71c763dbc03e852b00ce17c407882c500fd022604487ac80ff1fb41a189ed08720e9c21a82150b0901f603e86491b2d01f632b80a680cf019c2f8807d00fe0c3404c80a79c7e18c204cc65700cd01fe64086490c6901f603384090c5a365a033c52b00ce17c415182a100fa18b4189862f08ca135c3f68db9144a09cc2c28439098101f62f882a105460a6c033852b0fda28942e58e730f5201f43148db91bda37e46f3407d88ca169c8648d4d090629ac51240678be23dbc033821f0a560fb44f684390b0a18ac6cb406785420a8c29588130fda00ba005c00b001a234c0de8067114a0d3c03e887b11223a2436786d913a63a4a03ec06700fa4284064886300160034452834f037a234c44881170522182439986db1aae1b44385877d05d60bbc29f807f11e6431c477407f8ca2184c27a84c7148a129438b882080cf019c02888f280cf002c46988df001a143c03e85ad1b2e3e3405388c68017002c033807f1a0e237c232884900fa36e4177838f1fea0f4447780bb064a39fc04c40bb91e60d5c2db806318f609ec14088a51a16218a03fc00b118e019c03e88df1a0e368c05d89d3227201fa05dc00b109201f46d188c711be019c68388f3067a029e43d88910bfa1184301828d0271019e005884900fa402c45b8067118e237c78d8da308c20f7427387231aae345403fc84913a622941a7807e80cf01f46cb400b82d6160403e8fbf11e601f447788df08c2368c00580670a3e029c45b406791de237c230807d0c2602ec1028da305de0c944e788910682019c43140bb89860e7c44887ab06aa0e1c75d88b70f4e23b204cc86301920ccc352887a80fb01f432b88f3013202ec47685ff017a22dc065910d029e237c76587751a1e3eaa065c0bd116e23bc32b88f3017623b42ff88a506a233dc3ba8d0f0196231c8ab88de819702647b740bd91de01f40de865711e602643d58891017a22947c887790e0a1e5c35a8862817b02e428f836114aa3e7428583a71dc502ee32b807d0f5606f43d388df11e622dc04c8f6f118e1184053c3871121026604c865711e5026604c833d10f6224419f8863216223ba04cc8a50132218c104807d02d60c94477858111e616dc7b688908133229403e862d064a401c32b81bd060221ec14788df11e60d4408f87ef118e11842fe89f30bb901fe7498e2d10f60d04431407d80fe237c424865711de23cc04c83250c5a31ec4528be100f9026642487d111e60d5c64187751a1e237c2d68f6f0132231c4e98c69116e0f946a6407f91be21240a7865711de23cc3e8835719061dd4687807f01333dbc73688c680ff058c19e807d867e21ec224886280f70cf47584077867a3cac2d78e2321d233741c4407396f219245bb406b89ae04ca01bc5791f2500ce27a85710a3100360de8848801303ac22b8128800f146c80a88e90a262302000c03317ba01cc0038d771b8a00345eb800916e601ec0008a6700d5001e5dd807316b2001c5ec800916e640d4591800d17ae00dc55680c7000224dc03d8fe91d4a1a4c15686a7178e06ac297840314ce2f7a035cbdf008714bc424400d8086001c5ec800916e62f7481a8b2307a600dc55680c7000224dc03d806b178e37140a68101035601dc5ef807d092a128427f8bd51dce003203ec0e3023637bc34a8333144d01de0038bd900f60f4c01b8aad095a02cc579406b800e2f640048b7317ba0f4c000806b0042138c23d896880d72f74000807b07fe001c5ec83d3006e2ab40a6840301662bcc3f084331005010e0398b58806f00245b980010cce3a82004c0090067001c3088bd88013001c5ec800100122d646e280211c89002605e8bbb008a00245ee800717b2000449b807b0f262c8c01a88490bda10045798bd7006e00cc75282770d320bd42268d44806f00245ee8001126e0bc4179910300861a32004c00908e2001c5ec8001155a01ac0a5857d16b201dc01b84e280ef001c1eb8bd880d72ab40a7800717b2000449b807b164603940398b5900ee01f41db83d317ae3d2477086770d2e01ac08c407d800e2f640048471006e20ca03bcbbb00f62c8c55680bd00e62d6482180558cee015434b803280e7001c5ec80010b25015633b868b05e227d201bc0e7000e) (ReplayFast.packedGroup 6 0x19a156c8a3113a31a444f4089811241aa14ec1191e9509de88f826b9fca03f2132c92518410956102847284a31f24298867a8493480c4ef84f713a9084632b8e7e803f16dc00f40bb89f616dc1ee845108ea3eaa03bc5db0bae0ca47af40419c4642841b28076802b092402088510116214c00a876318c6475c41e40418116341c1088839017620fc020883b0116214c1a88f5b1aae1df4641884e84230924108884e8493022c68342118116214c2db8211041e02ec020883b04920c8c32087770da220f41b48d9d10310926424808b10a616dc05d883f008220ec13d8323064e026432087050eea1b646c086b50ade03f44204211817616cc2e2884d0b962104427808b10a621242ff85050c761de43828041107620fc147883d06b60c9c069ced5232902ee424808b10a602ec41c85af067e476406987f71936213c108858d0b9621042828451049239dc200860d0f9109262d782431f6214ac6194211817620e419f80d30fee16bc10c8181064215cc07d82110455034e425884f008220ec2fd80bb10720cfc41e808b10a616bc2cd90c70ef2364c31b80d3021607042a540d3817620e441e804110760a34178808b10a6476486387770da226ac0ed87790e0a166c42485b704321ad442090bb08a2464c42640bb8116214c020883b107a42c442740418116214c0208839109e212441e8603218e1de438288470d6a21046448085108631d442540858b364652020c2211072021404588530e2e16ac2db80411079021641c85ad017613c4042884e817720e405d80d31086212441f808b10a6211c8a8883c81a70cf47b788491086211c069834b1bc1034e04588530aa6349205dc84f0bae176404588530b6e211c6838e130e8e3422042c08b10a638bc042883e802b18743a28e251072212c05d8c751bb6210c00a8e788177187441d832d1c9d022e05d808b10a20cdc196801504a220e205dc0bb109d02f614883028177022c06982490c920d2c05e883910a234e441f883d052202ea124c249201e14744228849108e022c42880bd1072169431287631a6e1d342ba876b0e0a342442742499082212405e88390116214442782810b72114410b40bd817a0924128c29b067644a2124c08b10a220ec4278f050ed61c142ce88490d6a465442040bd907e022c42885c9017a20ec1a285f7109e47b43b4876f0d92198c41e834d05e23b341bd81c104f63c0c2f140bd8492211c10785c9011621442b9845d017a21044248f3d109d09262e4829f053a08ae08685e281a7034c35a808b10a220e43a287631916345441f87331079034e06985271b85034e069808b10a211946dc84d7071e3fd44ee838d045509162328db9071e1fba115ca1f1095037e420884909f2211a069c849109e034c09988451086022c26484f318b1034e6e184f5201621040458851109e167442185f51b82211a045c84f0116172432b80d3107a370c2d685730cae193c1398633148a0c3415e902906863bbc7fc8e410d6a130412a84b50ab60e92064c6571b2d022e2e486570b5a18c4278845d1092195c0698dc30c9e18c431982ef0d6209cc27a8325108e0324140883921421ad41078e73122e2104293840b07e2022c228849501bd03261a5800106f6090c37383d91bed007600e80c8844b007448c4215803a0852111c01d0a15011e00e8046843700742a1420d803a0b8a0ecc01d03b1082e00e8412840700744e241df803a15720eec01d0dd505a600e8168838b007417c41b7803a24c20d7c01d219d066e00e9044832700742484189803a20920c2c01d14fd060e00e87b4830300743cf4175803a1e9a0afc01d0da9056600e8b8882ab00745ab414d803a11e20a5c01d135d050600e8ad68273007453c411d803a298a08cc01d1449043600e89e282030074484402f803a00ba03ac01d00e9018e48f892317f9017e02f8c390a6230ca02fc52d185d01760ba8c3080b717c4279405996da14c45b5404f867e0c82026c1810a65012e5d582e117d5007e31e87470f2d007608e87c5003a018c73f87bd0f22007408c811d0f8a016c02c805d00be013432b87cd0f5616dc00f8789009609ec80481a5064e1e041b0879480971eac080811d0f8a018c2d7801d009e012c73b83a50802172c80b87c88217083c125825104be08d200fc01d020204743e2805b003e1b047b7810c8203018c08e87c500b6017417e808f8c1a4282031c79102021f34301878702320d2c3de82810b3e1622026c11d0f8a16b431b401d803a023c3ca816b064a04641a5811d0f8a016c02c804f003e012c026805d00be1e4414881410f0e0d043c4810b05fa0bc458b814b0f9a04e4301820f0eee1dd436886d91d0617941818e930aee08340a7819d09ea018c13d917f0f32053465b8c2b0f6d05363d08edd0fda209c3ce414b86ce04620a0c791003a023c3ca81190e66355c3be836702731e443e690c70f79023e08c811d0f8a016c02c805d00be0d9419f833d0f9a1e443c3878921621ef200ec119003e007465287810272016402f805b00ba1e24025804d0f220bf4178808e82731e0408c811d0f8a0cf41b4811d0f8a0134025865715cd046608c801f003a059c025804d15aa45d43c0411982321e0408e87c521a645d40a787a5027201443e6413989ea04e43cc85bf1f561c843bd863b0c061e4209cc04f0f5d)) (q (ReplayFast.packedGroup 6 0x6f40b1822d01be22440959180845b022c4e9421b912223bc47985b701162294068860318c1037e045800b12c221ec45288ef01a2037c08b8b910ec6322c1a7892b1d25037e068887b0bee022c0058961114a037c47941179092446c00640dfa3962242045c0d11122022c43180df11a6003408b887b09ca319a08bc89101be00344698117037a022c43180d111de1674005829b04e223cc4b886a5133a1d1414083530ed61dbc36387050cc60dec1778d090aee08b41b18e8f03822d9416a8e8a81bf022c43188ef061a403418388df00160ad4463808b10c60344477859d116e48541ee88f3133a243c41182b701be053c1b2821a860f237c068808b10c621ec633876f0cc61da4448828d0016252415a88c70bea23bc30a84611cae23b413888f30b82349c00a828106a6355215ac08b10c6034423286a510f60c1c7fa838d056a0e6c475430781a2022c23286a510f6002c4a485f105162244477859d01fe0c1a186c01f11e501be23284d70fde381435283771f5e0e6c1cc806f0756159a138c08b10c6007c477408b91de034404588f304e2388c1864271811623cc47780d1061a022c47988ef0b6e2244301834b19ea1dd432f80d11bb63d9a045c3631122388c43d82f101a2388c43d85f70426224447783351e0a1da43b785c91a721b2433185491d9a022c0e0835306f609ec73a82710bda14d42f543138e02375a125cf6f09e2291438741cd836e083c2d883f70496027c0e68074861b028c43d42d98ed61de416c87428603007c42e42fd8c3a03440d28e6f00290066436801901750be643082b9803e23a213ad11b0029077e27b88b481473c143b1865f18c6028a05dc5b7218e02ec443835119ea13b418b81df111205d417c41dfa18e02ec4438351061902ee86380a31a1e077c05d888883bf431c00f88570146197c2db8275062e0d2c8ec8e2314aa21bc0ef8f050a7509d686382b90b6e05d413a40a3a18e0c0415c801f10ae084c17e87490df216dc18985ff112a028c13ac0152186223a051c5b706c205d4447888907ba144421280a30e9e09d2189c5b70c76223c28886b511110c36670888e85fb0bf4180d0c70b6e0d64320888f09f6224217ec2fd0b6e0be600a90c305f10bf686385b705f23684446844b218e0be439c82fd1d9622240ba80b90f5e22542ab8cc885fb431c2ff889502ea2224228889085f3431c44742f58b961612176c39f15c50bae2d482dc85cf0b3c068422585360892111c29b0be1007e2cf82810e761d243a38d0f18c6431c00f80bb8dd2223a00fc59f05021cec3a38c63218e1d2c673801f0b6e02ec1ab801504460ae64469169111d088e4448175110e22543d785ff0aa902ee2cf82810e761d1c63190c70e92197c2c48c831a3a175c3008e1701a2142405d8015111205d444a40d1801623c2003c00711f100de14888df1256143c23180d10af600da0a0c8d90282228446d82b9044622320a0c14111ba195c4698dc31cde0b6c29342e58cd2124a0a0c14111b10b862e386cc857316746b1422399161ccc46d859d1e82234c42f88db0b3a1dac38291950d6a22ca105c31d0445050645080a511b6359c44640a591a602943bc80bba18e2232052c0a5111a02ec39e88d70eb6076c38286fd059e16dc35a88b308a214148ca85d30a7a15bc2b6859b04f61dd421288d50db2028c137834b06c222846a78d81064a45b443b40a5814a02ee42f87050f2d029631c86b51bf6223427688b3135223446968c890eee230c3688f6f068221dc3ef8384800f23a400385ad014a0b744608007119e002c481859b0175029605288ae800f02944578885119e11842a28933028224142d0820b0572053c460889b051a0b840038f8485c3226c2d890c5030220342e2860711fd0ae646083dd066a0ada10ec3dd1181082e4428905075a21b20a0c905110a0eb435a886c814b221446789030b3623cc052886d0d6a230405dd11f0b7211447ba871e814b070c332889a810b11a4151857280f7010403d910d010a0144481408586c208740428051067a221419f80a511fe436c05d88f8814b0cf444d88850abe1b2a042c33f00a221b203dc04100f64434192833f010a0d840a0886110aa215c05283550c06431c13d877719de1b4442d8d990a220f740ed858304de028c80886ff089613c410541419b2e0214140859f00f6431419f862b02820ae41aa86030b110ae6437889321b622542e2818082830d8410e80bb87363e3a052c5b710aa402442b408580f6220444b835505e20d8452a81dd1b2e18b45f7860f1bc6123203dc33d02821a92020c8cb00f627bc020807b042616bc19f88c5118e18dc04288cf10ea23242a08e61190e07043908d590176230c70080a4817716dc4458f6b0eee1b2414682f11386125435a88b10176344472f82b8810b233c44585b71ed61de43828085014b1ad4458404180f623140208e2321d2231c1a5814f119e029422e86a480f701444678445118a0b84467833d118e0a6c03d814f05ca0d2c66a42e5814a117417642e19192014446788c505c2231a171c10d0b090b862cd82e10ef21c1417185ad10ba0a0407e81a505ba2482171c2e3067a1112171d0e108890b8627d854119050b761f287a880c30b7403089d685bb13ec28a8848814f21c445080a7113d0b6e89982cf834a0052165c52102c6) (ReplayFast.packedGroup 6 0xf040068dc900a62de4073816d00f2015c03980010136305480086950d3235e4764827d0129026e0009099013607a42ad8baa8137000c5b08131008a1f6a039c04b184a12140068dc91846009c0018b6100e6127c60a84291f6101ce02b8ab900a62de403c800316c205b40738f4d0d2a1a840a982ff0281015e0298b7900062d840258c25090a308c2448c13078211c409884951d1a3d32029c04b184a12140068dc90912304c6118ab9004e000c1ce8b0122fa014c00a819118220dcc7d88bc680a7000c5b0842920e21064214903d0d0a3052025c78b0ff100fe6128da309e5009e613800d0a5a30943c98c228013000c5b086111982012a001c0030012002a001c003184e14b46118009028e253a004c003184e0024611852d0019002626b8003184e0024013852f183a051c308814d1b8900d606381051571009e01a8c1d007e00d460e8147004e000c613807309663054029816b16f211545808bf703ca015c0888c2480e7014c01a8c1d004e000c61381871602309481a84010cea2cca029c003184e21240b98f0b16f100d62c984b3182a05ac1dd80270d5d00260a3813d026e2fac0048b32804f009c01a81bd006a009c0018c270a5e14b460e8c2307a6051c271847100a500d60138003184e00d42838014806b000c613884902e634045bc40278006309c0138035184614b4424895902fe05cc6088b7904ba1bc46e240358832000c0608c26804f10640018c27006a14bc2968c1d1846009c6868b00806b01cc01a84190006309c463809b018312cc0138c151602106c6868c1c813710648a68c25013627f47d6409b984e305420d83fb183901ce238800d00a700d45998003184e14bc2968c1d184a308c200802715722c040c3894d16f100fe06680c701822f1c07b8ab8806f033c1e1803e806b00340758003184e14b46128edf184500ae0f48baa804f000c61384190842481460a400380e6000c0138dc9005628d4608814503c500ae0dd8015034a000a013c07312e6051c0398597024e1d9a001c07303aa030c60a800320062de47f8802700562c0401a8137025500d60d586a70cfa0312013c0730006400c5bc8ff1184604fc01387d71601009e0ca80148007030c60a807303aa2fac09e80371846026c06a843b032a3fb40138ed915de304c8a68c1d157200d4029800281ab030c60a80371846026c03981d5140e3e8c01a403797d604f40618c1500e607547428b79006e06ac353867d00562c04062cebf08324812015c3c9032a3fdc0158ffc806f3a145bc83c900e605ac0b78ffd006e2c02061c0c3018a05ac3f240c5821e2fac0618e8516f2037c59980e5026e051c0ea8fa70356335c6d486a708e219f480d8c1d07ae07fc062807506f22c0406a8bc6821f184406140df80e63e8a061c0731f46308c1de804900e60754599803520062de47f88fa7054e037a01acb331846043c8a6803517d607bc061403598462ccc01a813f20b205ac09682d301bd043e01a8beb06f22f1c09f8d6f17d607ac5d582590ecd030e0618b9880e701cc258861280e7043c59984b1184612ec60a83bd092a0754139816b0316065c5bc8c11007e03941b98dc9178e01cc8a6813a821f049413980eb096e075424a84b1184612ec60a83bd024a043c238814302d6065c6be8c111b92078e1b9814d178d075606780c70182307455c8fc3160104960a180eb024a06ee0cb876682573e8c599409b8786026c35b8c1c82230fec6094105819e03340608c1d178e03de58090110b620fcc33640e1821a4442061cbeb03d607c45d58bc70fd200ac06140d18d1e1ad47d840c3a11e3bec3f4829f020e0b4a04dc3bd078230541c08c12804706d40fc809b004615cc63681e2804706d40fc809b03aa15142cb8b6101e2008c1c685ef027218440888c23229a0e4c60a409b81e22ccc2cb8b61025e038401181b5071a0a9c15f8627027218440888c23229a30544c78253020900a6014808b09e216a463983e5013601c403480c30396071427089dd03b2143406885c70b0a087c1a340d18186026c0388069038a022c270861309e21962061c5a907363e6c63983e50b96001204dc029011613c42d4839b1f3631cc08b91372022026c11b90ef089e382406880251f3e3fd482484410a5206f463280f702d60e6c7fa8c7303e638244a7834906362c244df85311335026e1cd85a91f36045c63981cb0186158c1cd85a91f36045c89b802900ea026c30881d8822f0f5422c80748187158c1cd85a9226e404463981cb0052022c2788f9b00ea3f5c04d81d902023fd43058ca1129e207435281d301860002014c08b005231cc1ea85a907363e6c22c8075021238244bf40d187ca171c3ff4029811612042d4839b1f3631cc89b80d1058e00a2061d17d0185034603481090ba2328a045c5a907363e6c1f284151a8e036c65183d51f8e009427090c90212124a039c201079a0374239403780563fda006c8ef01a2167400691ef0436045c04588a501a2442446f400d811606ec068400b8116229406888d3001a01cc19288910c12002c47585f3006d002e10d80d101162294448800d069e01cc0058347037a23bc19280df0b3a157c47685b502561d2436c822d1c8d04ae2e485cf04f64292039c00d037a086c04588a501a208b40b1812b03760d3c039412b801a234c46f850f0116)))) (q (q (q (ReplayFast.packedGroup 6 0x32c44d409591f2229c66291330412005427e8151193e44ea039c0290046003403988f9114e44cc114801480e7008c00684f103a636bc3b18c8b0e660b6c4574023801a008c0398095012e026c42c85a51a2622740148099114d026e04b8095001a01cc04d80b710b600a44ae809910c902de90a88688137025c03985a51a26026c014801f1179026e0068073012a025c2d2809909f6180c04d88d5066e023204dc4650d4a01542fb803111e9026627d86030be63894875891100621d8c1af8c63002a352c31d88fb060a05d446c4097812a180c03980230c72228c430809709ea311c1c8802908ca135c47086a5081a059402a4097812e0cdc63b40978b6e239204ac857003e225a039c4f110d6007c4804023801a13c401188e710d601cc04a800f0eea1b6484e8898812b13c4011854680e713c480c402385fe13c401181d306b60a443018806804701cc00682ff09e2223c27d835d002a222442b80231d5a02343b1814118c605d46a58894811b18042318e130ec618942b4856d218101ce2788d67111e0bfc01180b480ab01cc442887900aa21cc006808d10ea380c644408d80aa21cc43c8073110a2204046921511050236440800d00aa3dbc192887300f221c4039888510f214441a8809910de1c14301829101a501e603c8883012a13c4046409580aa21cc43c8073110a21d48ab88810e421dec05d407980e6221443c805510e64854440405580f20254438805509e616b416e405580f20154278888280ab02544388073110a21e400684fb00aa21dc23186011c261d8c71282eb10f90256039888510f2003404a81fb110502560068073110a21e427d83e500aa21dc23180790c02384c39384f110ea1324299844b05da132430084fb19220c3c384857523390156006887900e6221404a851f002a025c02a887102c60d74033888280ab0034039888510f213ec04d888300aa17642ef80311101015604b809b1026220c04a851f002a0034039888510f213ec2f8808505160a84437802f0c060d7c72a880d029e21f402a80298abe00a204dc09709e201e204bc0950a3e0054039888510f201e443a84f308c20f942d6830b0f5221c204ac00d059e02540ba887e812b01cc442800d10f213ec6a587790e7a02541cf8752812b0f948cb408d910201cc442801f1e02215203cc88100e6221403c8883003e2bc442a407980e6221443c8881001a13ec2db859d05b21c1403c85f50be621d435e887c80f321e4039888509f601e2044c0bb19d23d0203cce03006101ce43c801180f2195c00880790cae220c006888100e621dc43991a70e3e1c1477e4011816e004203ece95000501e683d801080e7446c00840578a5205f202ac5b10111014e30d880a8097023403e4047a26620f2021c221121900fe1f38f54807311844a04035821a060a013c4df09c201d2011c88711320cc442b400b81ea32ea004c2ab165500160aa801d0be2071c09c4003800a00346e480091602000c5b080231666038c005917d215a309434384010cfa204455c400b800a008c8a683fb184900260028c23001a00242968c26801300340028009182a37240028c2300062d8424f909316f200140118b3300062d840b68c251cbe0fec8a64009801a00140118b3300062d840048dc9212630945bc83fb02da453472f4009800a308c0018b6100462ccc071812f092a13247f68c1302061a343778dc920b60df43c240058016309c0048005183a008c599800316c2009c0b580e3019e14bc66b40278016309c0028c1d00062d840bc8042801700240118b3300062d84005802716f205b47f382f30c222faa013c00b006a000c5b0803902ee009c60840358012000c0118b33160245f401a8b79007300e40c880148073304430887fa806b2844775402b834a0032005cc25000a3074067800900062d840118b3301c601148d083bb077e305460984af0906345a004c471007d00160028b79184a100455c802316660024238894c80130f4c002803516f2000c5b0816d184a100455c807900462ccc3ec849510662fac02a8096800b001424a80090016015c55c400b80062d840118b3301c604bc08d86990dda1a546bc90631602035c61283fb07e20ffc609800b1ba20634336866e8017106421687b1182900260018b6122fa05e48498c26800b001484983d3000645f400a81911822002423888330ff50026608800316c2008c5998fe705be2fac023866e800b309400584011572309c0018b6100462ccc071812f007200ac0bc8c1509ee13fc002847102061a1c33e903d160210b445a400587a6008c599800316c241844da883317d6002482783791d4a0f942158001054e36a411880048057000c5b0817907a6008c0158b328073000c5b0817907a6008c59984a10057397c238883301a23712013c25d04d200ac00040238096008c38c8c228047012c0118c1309123092011c4c7006a014c025847100062d840988023178e0364013803917d6052441a815f182a372424f837f099d00e602980d903de07ac5cc8bab047a096c4078cca8047033401381f100462faa013c4c700a6012c23880270072372402bc401184900e60018b610262011476486ad007203a40d58c1502d61eec8be402383da07a45cc8bab059a008c6f140538096009c0018b610262011455c80c7184a12142448c231826) (ReplayFast.packedGroup 6 0x1dd41aa82f10c060a34368843d002e0ba445188e103b6013c6908138811f001402a808f119e001c2fe8461029104e60ae813882931864006889b0d6a230407c871d1d36157c47f408f800a015400684fb011e01cc64381450e420b44465889f0b6e222c7b685730afe1174273414588c2003427d8c870c86003c390877509ce1b642bf8d81110d023e19f8e290082244c027c213009d00161a0808f07d20f9c002414389b60732047d007068213c40a18dfb011e3ed430f86c08287401c27890a106823b0c0e790a72046187a09ec8b5118222c44448d8f1171006e649801a82770af43094137918223fc1d088dc82630824194861b0b7211441408cf30b3e1d2436c86c3217238b418190d107b60f7c14c82970cb61e8a097c8d901fb03f446e412d987614b4620412b803e226a093c90311560ec44654125a1c2039a04cc341067e015404c88a70eea0d4436c8d810ade1ad404c87790e0a00348ca88b88237195c15382211ada34541a1411186b642746378730821f0c9473f8b08820b0d54444410385062fea07ec01f10bd03de02d88e881eb0c0446540eb86a21b8474940e991ca225c4dd88bc81cf00ac00a40e386821b0206fc02f02720ea2045c1d3011503662d088f481ab172467640cf97660dbc1b98bb0816302c406740d387e219b2067c19d0029032e15e857281930204808816106da059a063c36b0ead031600984f28033006442e40c381da066a060caf515960abc57440b780de045c69d40a789fe077a052c5cb0095026e37181bc813302ec47a409786a2216204ac355112d022e1a3800280fb0d1403e40738cc20d541ac40538a3e1bea023c047136613dc4d6404789fe13e44e6402382e2068400a401990d200644368053008e022c4328023071a01cc064886a80e7287c432402390b60034011801300e621ac2f991c5132a131c702885e8117011c42d800d00a60064436802300260e6c639806f07d202547b7808b00d21a44657840e812b21ac26c8efd0e561d242638d0f1c0a469c42f408b873616a47cd8c731ede092c522875480df0e6c2d48d3b082a0f5478b4047803221b400983e50b8e01bc2d4839b008e419a037c0190046004c039806f10d501ce00c80c910d901be432886d226600540068e25143e1d8c1c68d3700d6122c702885f1f7a053c0a88e8f10b1014e00c886d0046003427e84f9002a44cc42d40198046006427d800c803321a4011801910d6136402980291a26216a029c865003221ac2f98869168200c200cc8690b6e004c2d68f6f064a01cc43280190bae176c2fd863b00aa1de43ba8e2f0e0a1b6442c800d06a20c0c103805310b60f9417a40539526465200cc07310ca14dc4348f6f0b5a008c009800d01761ddc00c8e2f00ca2164052846300a500664348a930c72004c02a83430116217c037885b08a20062045c8650046118c0d8885680a7014c42b407380e6157c43340738736365c009808b0c16216c7028c2b10bd01962f882c50fdd011e2cc84148047239443082b9008e365c4308023211a000a023c86111ca004c02388b505f216e40358657001a239c011828108a229a42fb85f300aa23841cd8c730396124c76281090309011e43088e50b3e00a4470805b11d2195c47380230be6242c3b58705008e003202dc8e5003e2182011c325066e3dbc473401389e2004c47388610b4a008c474800d0e8a1dac38288e5008f218414080fd034a22d4021d1330029004e02d80231136016c011807305fe011c2d5804310da17c446e860908c616943e387cb0c3200343a283370ec61f8c69b88c11f7a1d3401483e307c223e42f9880d05260a540d2801280b7011c03982ff0b56010c352845d22523a3c69c8325029e13d427487210eda0262023c04300e6003427880550faa0d2402d804710ae21a414682f1034a16740358e9d002a03fc1b2820b22520e5472d40478086015402d87d500e6011c1468c670ed21b242fb800d05e23b340d28065038200546398f81223623d445c899511a9011e02d804300aa319c3b587050b4a003444b828101fa22240d2804680b713c41a480430faa1964001404380e6016c2788023120a1d941a4886b008601540068f8106ca082c45f8f9d21de24040eb88f70502114483281c31f0e2e5202dc4f110d6008c482807305fe00342d5805b1202236c14084d9012a3e0445f826b234d0256278876480e7003404a814109ee118c2788073115a21ac1048097002a1dcc44c4097804613c40398905012a0504456886b041244cc45f91a70e3e24041ee861909b216e48ad8f0f11ee157c47e409589e201cc0118905012a22fc8998764812b13c40398023120a0034456886b11320f7488d80151aa2357c3ae4073812e01cc00684f10136029c04a885b10d2167405b85d903a63d7205bcf7b04e9025604a8274814f025c039861900460034910886d1182169410483dd120616e475684991eb9026e039800d09e20504231809b0ed61d8c3828d3701f21d342ba885b1a1222f204dc1d301333ab47928868812f01cc011800d10b222bc44e809702821f048d3409788e2125405385f7223639a204ac209066213f40a88c9f1de60c2439085db0eda205a039c02300522574039886d10b244cc21f801480e701cc44384f1001a008c01480950be601cc19888170ec634dc6458ef3002a)) (q (ReplayFast.packedGroup 6 0x1c1b08f21053a116a031c04f000e00e401e83611e4200140de80170c5a199c16b829d0d21013e01c804f007b00e400385af1c6e199c0b0841f0102097c73b403981ce005c005800705fa001401c8341067e40741c88055007a017c333860f20ba033c0fb826e80bf31041b98000807b00e40038017007a4794243403d850a0d0439b800a8073005c0058007000a199c01c897320b900e60028007131a002c2d786330cce0a7430781bd002e388c48b8a9508b6017c1b787568017001c17e8005001600f4294852503223d2c1f5820b007100f6003800b011e263401e80f3053a039c00281bd20763e64348805f018e018a01ec0e7000e002c047898d0b5e18dc17e80050346458c4d4809900aa01fc13080d3153e3dbc115831d00790266073808f23ca002c00389470f36030c82e408f81ce002c027c00706c2013c12f82b10b1d013e00383610b5e24b2005c00705fa00142d7822106820cfc1c8816302d601540058241047600e4027818d04be1f9c076808e809f0cfc0058039047609041a0800702c601540b582fd000a0e44110804f04c2068c7d7808f95421b14060404f800e0bf42d787e701da01cc0d64039800e0bf400285af0a4a172c496400b800e0cfc0b1820f05fa00142d7800b0a4a1eb40c88d348017001c19f834100aa0bf40028391164e00241a581410f36053c2d7892d0ae616cc2e285cb08ba0ed40d987eb026e03ac45182671139002619f834112ee001e17e8005102a002c15380391d0e069c002814100120034371810f000e0bf41c8822118b62d1c5c281a909923bac34686791fba10044c1403981620d2c00682fd000a002c1c88009011e013c14580990c2e13b431f803900f6039a01cc7750072234444784c908be2a448e04099811e0cfc003800d05fa0014005839100122374073807b09921834132408f81620d2c003800d05fa001400583910012050404c8327011e1324610862d18ad023e0058009000e02c400681a901ce001417e83910442023c46780e305ae2e0424983fd168615ac74b8eea81c70bf427888ce811f0d2c04c8327001a06a40b5800502820bf41c882210c0218fc3ba86d91bbe36042bb857f011e18b48608b310eae03942008edb156d023e1a5809905fa00141c881410c0218fc3ba86d91b0215fc193828f0bd242ac04788c508c6139a047c5af0c6e00140a08601091a124c22e8437011e0e6c47a408f8736023a04cc00502820bf445188af08c602640a288a7113e0e6c27884928163001c00682fd001600244048017004602c4067c00d05fa033c039805e819f00140a0800d05fa0e4452980cf08d630e459c8c2d0c5a127424b8c0f064e0acc15488a302ae22ba067c2fd00e502c6039812c800f001c2d7863700160a9c27889b080af03c48178572800f005c006800901ce001c16b862d0dc5001e00582a71f5e067c0588009017203a434880070225002e02a8005019e015c0718a0f200e0d0417e800a80af401c002834105fa25cc005c00b016204740cf8056823b09b412e820f0c4103a61368e72819f13c4803405785fa001402b80148133003417e88a3115e06c4443408f85fa026447c407f819e0dd41b889da807b0bf40028141007a049c19388aa807b003417e845100e6230444488b10c8622d2004c60b0011005e17e80051029002617e80050012002e35a85248013428402a8e87034e3ecc73f800505fa0e443088dbb0476256a003c4f107de1a441724005811e2bc401e807f000a039c006816b002e16bc1108d890012325400580e90332001c4f5862d0796425425a8cb704822bb4077c0ef0d8a1652003c08f007a01fc5788009192a0e7c00b80051b1201542f78a95075e15846fd8dff07ea001a077cac30a622afa003c55f000d03a60058af1011e00f40048c9500fe0014039800d01d2245c65c84530c5a29b2074c00b15e2023c01e8009192a01fc0028073002e362402a800d0b5e27ac31683cb212a12d42af85611dea03a4797821501de2cda074caed08a5002e578808f007a00241cf807f000a01542d78637096a157c27880068013002400b85ef098200843058e7e801300f403f800501ce01cc0478af100aa003400b85af024604847d7819709620654005800904de1ae44f5862d1f62114a004d02f054a1ae4004408f80fe001407380170bde16bc04784bd098a32340108147024606dc152408f811e46f400b8eb907920e7c578803d00fe001402a8d89000e157c1d7408f873e0014073803d15e201fc02a80170b5e048c817808f000e27f42a8400780e6311c0068007060a19043bc87750dfa343c36c82ad1b0204f42bf842308a203a4465408f800a047c27887ee80ff27bc78084f101ce005c0a4819305420a8c19f8213000a16bc0c4807f049e3b441cb891b01c101fe0028213067e005c15182a11e02039c0a4815d023a04e402081930632053c047807f1d0e00342f78401080e027c1c5839f02a615947308203100218341284153800e03a405d87751a1e39b444788e306aa3aea0a4c33f221a039a09cc15901be101c768408f802e0a84151829c80ff005c15082a3053a311a033c07f00ce26c200bc017007b00142d78657042234144f58021040a039c290803d139e079c6da40178be200140738055011e23142fe88e5000a01542b9845d11d2185c05d888f0eee) (ReplayFast.packedGroup 6 0x358201ec043007a046c02a4043807a008c01c8009000a2374021804b115d010e01e800505fe0d0c7b7403d80460024002803d11ba004c0328f6e807b002401e9121028100f623286a5059646ea011c045008601540068639007a008a021c0490086011401c80050097004c7b784650fde259403d8066809318e40048005025d01160218009008a050419e8f6e808b007c38b85f10087003401c8005118a010427d889f217e044444540398086003401c865700460024002812f01ce011400f84fb11560ca40888896808b240c457859f05020824194827711820f9428f8073113602f436e87050ca634f2021c0e7128e00e432b8023001a16b402a80431206167c140827705ba2302021c01f048d00f600f82f7115500e600480390282039c88d85ad0c6600141a18009028227ac17d820501ce00f41f28117228900f600285ad0c660d0c15380090282008403989eb08e21ac400680e7188e00f42d6863313d6032c23682c9004204ec318800508020fec1f8868f07aa116c90b8a710c0a02bc5338de7012243d406f403d82d61b8c536819700b237bc55840398b5a18cc0738f8d007227ac20b8917152a0b741b0845b00420034002820505120004140804514d900e6004800500a204ba011c00501ed006e1aa898480171c14329822e8013006c004834b092a002c01180430092000401c8cef0a4a017a01cc039050200f2024c4950012006c00580231cde010e1a5805f13d214a2011c0e70cae00240118072807b240c1a888aa8073001404b886c8047002c004834b0432295401185c51e6216b41714023801633bc32b801b0012003424a8005008a0be44de803907ba1144011886d026e33cc3a884228047145c0114039820a2302011c00511f6007c433401b801a12541c880a70a06010a005c009007212540058073000a006c315802305ba3e1a011c0390016001462f8009092a01cc00d833d0cd21ae402a862d0c56253c022803d069600340248023004a42a41508f9f02d63f4c002800d02062cb4178812b01dd012624a84e306e2040a011c085000a0b740d7852520220324011401b80e6001462f834b001a33547ce804900aa1ae433484d10d360dc41b7864d17ce004c00d4049800a1a3a01cc657001700241a5800b0c9e002424a80390b5a0b740394045812a240a01ec005212d00e6002800d0a4a3e1c3718d970035002e0028009069612542e485c50b96425c13085251f0e0ecc4168023116a23043e788bc8013001400480f70cae002a004c03d0cae118c00684f7001200142d6804b0c02321c390870d008a013426384cd0996132407a80391ede01245e5845308d638043a68cd31f0e037421883d903ca172c22180a880930014025800d009a13242318c870c0213dc31f80390092006400f84cb099a131c3ba86d90e1a0114004849504fe09f432e867d01ce0694027846b1c0206540558b02809b012c300800d09ee118c643870d001212540028d43022a013400c801f022a18fc3ba86d9009f039c2d680051b96053c748826705ba22f2026c00d00121254692814f1b96039a025c5ad007a003427b8009092a0014481886d0502012c026804f003630e42928529034a10642e582dd017222bc61b8235065218b42e1401b800a006a027cbcb179218b4307807e809b01343058bc8809b3dbc00280130b5a0034068805d0a4a172c39a90ec8097001443689030502003400484c70992233c0098bcb0d1e114a01ec00d000a002c01e84c91b2e03d4467403d8012002c0028495001a13dc62085250a5202e4583816b009a00f443682810002172c20c80050b5a3b9c02591e6807b0134004800b000a125400684f71882149429480b9160e05ac2e584190b6e007c18780bf00790136004800b000a125400684f71882149429480b9160e05ac2e5841908c6240c3008c870e1a128c773803d873e2af42cc87f0801738f4004c00d0016002464387210e1a18042808639092a001401e8869003213244158c910e9a363442d839f07b2112c571403d8012002c0068c870e421804280863f007a039c3ba86d90b5a18dc192874d06c215fc00f88ab1a9e225a024c0050f06007c3dc404580920114253403d81ce0d840048005007a216400f88aa807b0024006800b190e1c8430085010c7e1dd436c80e702d6469c23184e7007a1c3402684a300720e7c225857507b21c1c31c8495000a24ec0278ae310b5013e300873300ee11da01ec00d099200e6002801301e9002e004800500b50026004800b11d1005e1b382ce8013001400b800b10da003424a8903050200242928529032e066420c85cb02d60d84457889b234a0824399866503521b7464586c70dca43441bd90431dce19dc2d683e50d761614121826315a22b6457540098016240c0048005002e002c43682810f961f1c0a7800d09ee1254457897b234a054409882091182226c76386090e661b7436d8c970d8e1c2c08a8fa321a234ac773894d1595005e231800d09ee001427487231aae0024005886d1c5a22ba005c36701cd00260068361059d001e89980e6800b001c01c803d06c20ac401c803d0016013c1a08917152a0d8400b820f000a16bc0a58009049a090c35c8063034e0fc404d4009807a013c0048007002e002c002872500c6026c04080fb0ae5020601c803d0016013c1a08917152a))) (q (q (ReplayFast.packedGroup 6 0xc6024800d0bea188c3b18d371f7a39b44cb84fb22362682017cc6323ae2452014c049007201e446c800d117a17dc47288290091009e2758fb907ba26b2012c5a918e60e6c01a8029004a0724013846908ce04040868215013a10441ea8fb108b6035c1fb800720d2057418885270061009e014803500c2009463981c900ba07fc1cd85a9091e157c0138f15013e00fc0348fc11f2a035c00380850b0e00bc4b2906880d3009463981c900e20432012c05d005201a42c68c7303fe0744012806107360014249802700de40447cf84a880df103c7d880d7095101a6014800500dd00a60308c7303fe0e6c2d485630052072403484e1014a0762034c075022e027c89b406180c216a416e800680c300d42af8f1500ba01840348071810a001a034cc7303920e6c0b489d901c1018e004804880c30174238804900c2018c00c833900f1018e2af803500c6255c4af89530e5a2552031c05d0abe00d4031896b12da25e4396896680c731cc02e8e09038203fc02485f70b4a15cc633845d0ed21b2415d828d131626047ae898880c3157c02e80350092018403188a912c6265c4a889930ebe17dc18940638abe03fc02e803518e60704024861500c61694104806912d625b44bc89670a7216f43af83dd196501a62d280ff18e607042fb828f0b45018e024894b12be254c4aa85f7051e0aec6b8875e80c312ac19783311295017602b8c750009015e63981cb03fe0e6c2d480571e86124c234810d1a76105406d802680af31cc0e581ff020e042408680b6806b015c111805708ca0e6c7fa85f10cd2047c042838f0542375401a864500c9015e02e8465073631cc02b8ff480bb11941cd8c73058e3fd202dc06113be020c4a240518012000a020c00909f6109c0fd8775241500ce0048427047100c600a816b02c634e4032816b00661ff432380871a61008e03186a50045003e01180028013001c19a8325024a01e2003c00f00ca001c0a0911b00a20b9a003c051000e0b9c006913300be0024304805a8013012402584ff08a20f7401880410b3614dc2dc861b0b9a00243a4805d04121d02018c55f0061002602585b908a213fc24a846307ba192c0278227009a17042af80410b3617343a585e3086e0e141f383e900aa0784004400f80a2003c83d82e6801f001c03e8051001a010c0038069001e0124038845100e71ad4025407186a21ad4025850109aa30ac2cd804d0abe0102034c051028201a4039805a80d301c403484dd041901ce0a0800f00e6184c4f2814280e701440068043000e0d44173816b0c060a440a080490b6e0a9c00782ef138637bc03985b10d6a012c044804f1912017a044c465048a032c313810a80e72cec16085f10d61014600b800c8073167406c401780720144003832b0b3a005c0448f250ed61c1435a8efd118101460738017000e0cac792876b0ec634dc38291330b92446c2f1814107b21d3477e88b48073225c0038039000e0d341488051002a0cac89988bd11ca446c0a091a70fc61c8c2b791da80a3001c195809311c900e648181fb11c9005e00b80392236039a01cc0070656018c00b800d0282069400a9133007204cc0028c1f099200641408bc31f0e0c5201cc017000e003419581a5002a44cc43488bd0b4a1f8c472401780c6001c195800d002e01cc01c4017801e005c0324039800a3032018c2270099001e00680390062001c457403980a2227404b808b0bb217dc2f985f500aa229c44f88a300723d7204bc0510b3a22aa045c89d011600540288e4d1145022e44e8031115e01444558097113e1ca40454097806222bc45580510b3a227445180970bb217dc2f98f5d00aa229c01ccc750071025e2ce88290117446c0a0403180a222ac2ce8031113a344c4514031812e014445188ab0062229c1cd855f005222a471a85ff00aa17dc045403180a213ec2f98a470061025e028889f148e293a04acfcb109102468fd91a6811f008c03f8002811713ec01840018042000462c408389fa279a023c41d1092275c28989b6806f011c4eb877113a1000601b813524220a1c01b849502d6034400080cd0106035c5898373187e06445c18a5f0d321a0c506408380020f5401b8495041a020c53d87f4810704540b58b451cbe311490783fd032202b201bc613006e2dbc0908fba806f2dbc090816b18b204fc01b8083029a036c06b8001158e2c4c1b98c3f032e0a1c64e403798b21254908803718a5020e1ea820c8103007c02e4005800a031203fc00520ad01f6002807c80f7001483f4077800a4452033c005063d0196002865880c700141a3405f800a239a02ec00510d5016e002889880b3001446d4051800a22b2027c0051199013600288fc8097001445f4049800a2402022c00509e5010e00289048083001447b403d800a0284120808320fd00e600281d2804700141a4401d831e28fa007c00501150026080801c800b0bf40118009000a217c011800510c2003401180050032039c01c8023000a00f404b800f0eea1b6442c84fb08c2321c39084e70afe360402a911f10b6147c2ba83d910ae45447b685f9064a21942b185651a7a334c22c81c502f500f6011800510ae095c02a833d044900e6011800510d9008e011803900120014006803d11862314020889f119e195c6828da311620d0c4f284f90196222c22e87331abe) (ReplayFast.packedGroup 5 0x23741c886b5043a3e4a006c001000e001407e8601003e384400c4001800e039c00a8011000211943528017001d0006008801b008a0004006401b802a00440284015802a001c02f8043001a13ec008808101761dd46878017009e011488f80e718ba147c025401788ca09146dc84d70d4a241c1fa8a95122e3eec12a89dd0b1636c42ac8de6802300440034015800a001a008c00500c9002e14080091b5e1dac2f9800b0aee3dfa002cd39002a001400d8010802b08642e483631d1e019c2d88180800b03441b18015002e086469c85c900420074011807b165a436407d827919821fc42938005005a06fc0da846f18e601b2002c15d01f600140808383081d00862e4912501cd00762d882e1002a388c1098003064a039c27780550b9234e42f18a55223606040868077029e063c00e801103b6078413d88bb00422e4410b876308a234dc45a8fbd1165008602c804b00be02440264015805610242e48f9d004a00840028014804b3e7471482a303110086001802100d607f410580e68043335489481810b5206e415182190caa3a7c03f8fd1002209e457f8b2f03ea317c8d480b300aa2e5c35c8aae800b056c0c480048037199c74f400f8faa003a00bd1b5007900461b180d48007399400880e72236004407388e50006012400b88c7139213ec03180b5084e269c3ba8d4b0069005e00880e71206005c232890309ae23940298f73073e23ec3a98ce7001a1ddc7ac4017802e009447a401791ca01242d08d131179004604a8049037a001c00b836511ca44cc01b80090036008431287631a6e009c0a781dd0d4a2394024801111b211fc45e4021802e0d9489980211c4600940144021809200944ae401b8006232a00bc903037a23941248049002e00240464017837a23941248049003600ca001c049001a000c17f801680070124004800301ce012400685f50c461d8c69b913311ca118407c88bc800700c40a780490bea019431180030ed21d8c69b803f18c6003401784f500b6092488590c50bde008427d8038806b05d447d402180ca01242fa861513be26444be84611d3600844f288fb097e08fc48b8254805f318c69b802f120643141508a5506c2352c47d85c5006a33bc0ba81190466317c0948dca806b003401a91d708c203e44c0403f801a00ac02485f5123a26644d0846101f23e24020899302ea265a017c02b005e2512018c03111c900e628289b3131205d490088fa806b0b0c4ef40318056012400684710062247436987631a6e3ef4736892f008e403402d40318092118400685f50062188c3b18d371cda03e486a84f509f60f6469c89c119de34f43d786b5127d)) (q (ReplayFast.packedGroup 2 0xd84004805f0002001c00280430102016470080728013000400380050022002410c800f011e019c0a782f9072200344368e0b119e004c005805711f1003e0008007000a0024711805517221d8c69b80a311ba1da42fb861511d2118c007814f00ee0a2c44d90f7007623fc2af88f8801f0004003800511d2) (ReplayFast.packedGroup 0 0x1800701ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26313 : (runProg 6 (evenMask 217) (s26313,get4 s26313 0) p26313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h116 h120 h122 h123 h124 h125
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4362 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z6070,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1965 102),(R Z7723 u46 46),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),Z6634,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2169,Z3385⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1464,(R Z7000 u64 64),Z1464,Z1464⟩,Z2407,Z3692⟩,⟨⟨Z716,(R (R Z5460 u91 91) u120 120),Z716,Z716⟩,⟨(R u65 Z1689 65),(R Z7392 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4594 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z6210,Z1076,Z1076⟩,⟨Z1995,Z7760,Z1995,Z1995⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z275 u78 78),(R (R Z4817 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1279 121),Z6745,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2207,Z3443⟩,⟨⟨Z526,Z5002,Z526,Z526⟩,⟨(R Z1498 u125 125),(R Z7091 u46 46),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2446,Z3739⟩,⟨⟨(R Z755 u80 80),(R Z5583 u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1782,(R (R Z7563 u46 46) u64 64),Z1782,Z1782⟩,(R u53 Z2758 53),(R (R Z4016 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4740 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,Z6406,Z1116,Z1116⟩,⟨Z2025,(R Z7795 u64 64),Z2025,Z2025⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4858 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1317,(R Z6873 u64 64),Z1317,Z1317⟩,(R Z2239 u123 123),Z3527⟩,⟨⟨(R u4 Z566 4),Z5050,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1544,(R Z7166 u64 64),Z1544,Z1544⟩,(R u121 (R u117 Z2550 117) 121),Z3803⟩,⟨⟨Z864,(R Z5749 u120 120),Z864,Z864⟩,⟨(R u4 Z1833 4),Z7647,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2843 117),(R (R Z4042 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1165 87),Z6506,(R u87 Z1165 87),(R u87 Z1165 87)⟩,(R u57 Z2089 57),Z3337⟩,⟨⟨Z387,(R (R (R Z4877 u14 14) u78 78) u109 109),Z387,Z387⟩,⟨Z1349,Z6923,Z1349,Z1349⟩,(R u124 Z2284 124),Z3596⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5333 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u87 Z1593 87),(R Z7256 u64 64),(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u124 (R u116 Z2701 116) 124),Z3868⟩,⟨⟨(R u87 Z956 87),(R Z5842 u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1888 53),Z7688,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2922 57),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4390 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z6114,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1969 102),(R Z7731 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6658 u46 46),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2180,Z3413⟩,⟨⟨Z482,Z4919,Z482,Z482⟩,⟨Z1472,(R Z7021 u64 64),Z1472,Z1472⟩,Z2411,Z3718⟩,⟨⟨Z743,(R (R (R Z5484 u91 91) u109 109) u120 120),Z743,Z743⟩,⟨(R u65 Z1703 65),(R Z7508 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2741 117),(R (R Z3986 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4634 u109 109) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z6246,Z1090,Z1090⟩,⟨Z2008,Z7770,Z2008,Z2008⟩,Z3198⟩,⟨⟨(R Z304 u23 23),(R (R Z4821 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1294,(R Z6805 u64 64),Z1294,Z1294⟩,Z2216,Z3470⟩,⟨⟨(R Z543 u91 91),Z5019,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1502 32),(R Z7127 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R (R Z2450 u109 109) u112 112),Z3759⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z5717 u109 109),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1805,Z7592,Z1805,Z1805⟩,(R u117 (R u102 Z2785 102) 117),(R (R (R Z4023 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z6446 u64 64),Z1123,Z1123⟩,⟨Z2029,(R (R Z7829 u46 46) u64 64),Z2029,Z2029⟩,Z3247⟩,⟨⟨(R u4 Z346 4),(R (R Z4862 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z6882 u64 64),Z1325,Z1325⟩,Z2243,Z3566⟩,⟨⟨(R u68 Z586 68),(R Z5081 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z7176,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2581 u52 52),Z3827⟩,⟨⟨Z897,(R Z5785 u120 120),Z897,Z897⟩,⟨(R u68 Z1853 68),Z7655,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u87 Z2847 87) 117),(R (R Z4046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1172 87),(R Z6530 u64 64),(R u87 Z1172 87),(R u87 Z1172 87)⟩,(R u121 Z2119 121),Z3352⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1363,Z6956,Z1363,Z1363⟩,(R Z2318 u46 46),Z3619⟩,⟨⟨(R Z651 u109 109),(R Z5375 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7264 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2721 53),Z3876⟩,⟨⟨(R u4 Z976 4),(R Z5852 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7694,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u57 Z2929 57),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4414,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),Z6138,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1973 102),(R Z7740 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨Z225,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z225,Z225⟩,⟨(R u57 Z1248 57),Z6677,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2187 u122 122),Z3420⟩,⟨⟨(R Z491 u78 78),(R Z4948 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1476,(R Z7031 u46 46),Z1476,Z1476⟩,Z2415,Z3726⟩,⟨⟨Z747,(R (R Z5505 u91 91) u120 120),Z747,Z747⟩,⟨(R Z1734 u38 38),Z7516,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u117 Z2747 117),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4671 u112 112),Z35,Z35⟩,⟨Z1103,Z6274,Z1103,Z1103⟩,⟨Z2012,(R Z7783 u46 46),Z2012,Z2012⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u87 Z317 87),(R (R Z4849 u14 14) u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1305,Z6836,Z1305,Z1305⟩,Z2222,Z3489⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z5028,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1509,Z7134,Z1509,Z1509⟩,(R u16 Z2472 16),Z3776⟩,⟨⟨(R u1 Z817 1),(R (R Z5725 u109 109) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,Z7633,Z1815,Z1815⟩,(R u117 (R u102 Z2789 102) 117),(R (R Z4027 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4749 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,Z6470,Z1127,Z1127⟩,⟨Z2038,(R Z7837 u46 46),Z2038,Z2038⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1336 u122 122),Z6905,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2266 u60 60),Z3575⟩,⟨⟨Z615,(R Z5111 u120 120),Z615,Z615⟩,⟨(R u32 Z1557 32),Z7185,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R Z2611 u122 122),Z3831⟩,⟨⟨Z911,(R (R Z5798 u112 112) u120 120),Z911,Z911⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7666 u64 64),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R Z2883 u64 64),Z4126⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4785 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1177 87),Z6546,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2136,Z3359⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),Z6976,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u102 Z2391 102),Z3641⟩,⟨⟨(R u16 Z708 16),(R Z5398 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z7291 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R u53 Z2726 53),Z3880⟩,⟨⟨(R u4 Z987 4),Z5982,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1952 102),Z7702,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z6166 u64 64),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1977,(R Z7755 u46 46),Z1977,Z1977⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z4811 u14 14) u78 78) u91 91),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 Z1254 57),(R Z6706 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2194,Z3427⟩,⟨⟨Z514,Z4968,Z514,Z514⟩,⟨Z1485,Z7084,Z1485,Z1485⟩,Z2420,Z3733⟩,⟨⟨Z751,(R (R Z5562 u109 109) u120 120),Z751,Z751⟩,⟨(R u102 Z1749 102),(R Z7530 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2753,(R (R Z4008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4733 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,Z6370,Z1110,Z1110⟩,⟨Z2020,Z7788,Z2020,Z2020⟩,Z3211⟩,⟨⟨(R u87 Z327 87),(R (R Z4853 u14 14) u78 78),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1312,(R Z6847 u64 64),Z1312,Z1312⟩,Z2230,Z3498⟩,⟨⟨(R u4 Z560 4),(R Z5035 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,Z7142,Z1518,Z1518⟩,(R u57 (R u53 Z2518 53) 57),Z3786⟩,⟨⟨(R u65 Z845 65),(R Z5736 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z7640,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2809 53),(R (R (R Z4033 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4754 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1160 87),(R Z6490 u64 64),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u102 Z2060 102),(R (R Z7845 u46 46) u64 64),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1340 u122 122),Z6914,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2272,Z3591⟩,⟨⟨(R Z623 u14 14),(R Z5176 u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1565,(R Z7237 u64 64),Z1565,Z1565⟩,(R u116 Z2645 116),Z3841⟩,⟨⟨Z916,(R (R Z5821 u109 109) u112 112),Z916,Z916⟩,⟨Z1871,(R Z7681 u64 64),Z1871,Z1871⟩,(R u57 Z2917 57),(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),Z6578,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R Z2161 u46 46),Z3376⟩,⟨⟨(R u65 Z430 65),(R (R Z4893 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1435 124),Z6992,(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2403,Z3682⟩,⟨⟨(R u16 Z712 16),(R Z5408 u120 120),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z7361 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u53 Z2731 53),Z3884⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z6010,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u102 Z1959 102),Z7718,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u57 Z2954 57),(R Z4334 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z6078,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u102 Z1966 102),Z7724,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z4797 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1200 32),(R Z6638 u46 46),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2173,Z3386⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4900 u14 14) u78 78) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1469,(R Z7005 u46 46),Z1469,Z1469⟩,Z2408,Z3696⟩,⟨⟨Z717,(R (R Z5469 u91 91) u120 120),Z717,Z717⟩,⟨(R u65 Z1694 65),(R (R Z7394 u46 46) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2737 117),(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4606 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z6214,Z1084,Z1084⟩,⟨Z1998,(R Z7762 u64 64),Z1998,Z1998⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z281,(R (R (R Z4818 u14 14) u78 78) u109 109),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z6747 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2210,Z3445⟩,⟨⟨Z532,(R Z5008 u120 120),Z532,Z532⟩,⟨(R Z1499 u125 125),(R Z7117 u64 64),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2447,Z3741⟩,⟨⟨(R Z756 u80 80),Z5586,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1787,(R Z7565 u64 64),Z1787,Z1787⟩,(R u53 Z2760 53),(R (R (R Z4018 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4741 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,Z6410,Z1117,Z1117⟩,⟨Z2026,(R Z7802 u64 64),Z2026,Z2026⟩,Z3237⟩,⟨⟨(R u4 Z340 4),(R (R Z4859 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R Z6874 u46 46),Z1319,Z1319⟩,(R Z2240 u123 123),Z3528⟩,⟨⟨(R u68 Z574 68),(R Z5052 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7167 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3806⟩,⟨⟨Z882,(R (R Z5764 u109 109) u120 120),Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z7648 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2844 117),(R (R Z4043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1166 87),Z6510,(R u87 Z1166 87),(R u87 Z1166 87)⟩,(R u57 Z2095 57),Z3339⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z6928 u46 46),Z1355,Z1355⟩,(R Z2290 u112 112),Z3613⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5336 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u87 Z1594 87),Z7259,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u124 (R u116 Z2706 116) 124),Z3873⟩,⟨⟨(R Z967 u91 91),(R Z5846 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1891 53),Z7691,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2926 57),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4394 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),Z6122,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1970 102),Z7736,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,Z6662,Z1235,Z1235⟩,(R Z2183 u122 122),Z3415⟩,⟨⟨(R Z487 u78 78),Z4938,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,(R Z7023 u46 46),Z1473,Z1473⟩,Z2412,Z3719⟩,⟨⟨Z744,(R (R (R Z5490 u91 91) u112 112) u120 120),Z744,Z744⟩,⟨Z1706,(R Z7511 u64 64),Z1706,Z1706⟩,(R u117 Z2742 117),(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4642 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z6254,Z1093,Z1093⟩,⟨Z2009,Z7776,Z2009,Z2009⟩,Z3199⟩,⟨⟨(R Z306 u23 23),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1299,Z6823,Z1299,Z1299⟩,Z2217,Z3471⟩,⟨⟨(R Z544 u91 91),(R Z5021 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1504 32),Z7128,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R (R Z2451 u109 109) u112 112),Z3761⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R Z5718 u112 112),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1808,(R Z7596 u64 64),Z1808,Z1808⟩,(R u117 Z2786 117),(R (R (R Z4024 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4745 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,Z6450,Z1124,Z1124⟩,⟨Z2030,(R Z7831 u64 64),Z2030,Z2030⟩,Z3257⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,Z6898,Z1326,Z1326⟩,Z2247,Z3568⟩,⟨⟨(R u68 Z587 68),(R Z5084 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z7177,Z1553,Z1553⟩,(R Z2582 u52 52),Z3828⟩,⟨⟨Z899,(R (R Z5789 u109 109) u112 112),Z899,Z899⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z7656 u46 46),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 (R u87 Z2848 87) 117),(R (R Z4047 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4766 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1174 87),Z6534,(R u87 Z1174 87),(R u87 Z1174 87)⟩,(R u121 Z2123 121),Z3353⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,Z6959,Z1364,Z1364⟩,(R Z2319 u46 46),Z3620⟩,⟨⟨Z705,(R Z5386 u120 120),Z705,Z705⟩,⟨(R u32 Z1607 32),(R Z7282 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2722 53),Z3877⟩,⟨⟨(R u4 Z978 4),(R Z5871 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z7696 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2942 121),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4518,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z6146,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1974 102),(R Z7747 u64 64),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z228,(R (R (R Z4807 u14 14) u78 78) u91 91),Z228,Z228⟩,⟨(R u57 Z1250 57),Z6678,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2188 u122 122),Z3422⟩,⟨⟨(R Z492 u78 78),Z4950,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1478,(R (R Z7033 u46 46) u64 64),Z1478,Z1478⟩,Z2416,Z3727⟩,⟨⟨Z748,(R Z5538 u120 120),Z748,Z748⟩,⟨Z1736,Z7522,Z1736,Z1736⟩,(R u117 Z2748 117),(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4678 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,Z6354,Z1104,Z1104⟩,⟨Z2013,Z7784,Z2013,Z2013⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u87 Z321 87),(R (R Z4850 u14 14) u78 78),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1307,(R Z6838 u64 64),Z1307,Z1307⟩,Z2224,Z3491⟩,⟨⟨(R u4 Z554 4),(R (R Z5029 u109 109) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1511 32),(R Z7136 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R (R Z2475 u46 46) u64 64),Z3778⟩,⟨⟨(R u1 Z819 1),(R (R Z5728 u109 109) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1816,Z7634,Z1816,Z1816⟩,Z2806,(R (R Z4028 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4750 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1128,Z6474,Z1128,Z1128⟩,⟨Z2047,(R (R Z7839 u46 46) u64 64),Z2047,Z2047⟩,(R Z3261 u125 125)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1337 u122 122),Z6906,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2267 u60 60),Z3585⟩,⟨⟨(R Z620 u14 14),(R Z5144 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1559 32),(R Z7187 u64 64),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R Z2634 u52 52),Z3833⟩,⟨⟨Z913,(R Z5801 u112 112),Z913,Z913⟩,⟨(R u68 Z1862 68),Z7670,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z2884 u52 52) u64 64),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4788 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1178 87),Z6550,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2145,Z3372⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1399 32),(R Z6981 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3642⟩,⟨⟨(R u16 Z709 16),(R (R Z5399 u112 112) u120 120),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z7342 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u53 Z2727 53),Z3881⟩,⟨⟨(R u68 Z999 68),Z5990,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1954 102),(R Z7704 u64 64),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z2951 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4574 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6194,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1982,Z7756,Z1982,Z1982⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u102 Z258 102),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u121 Z1268 121),Z6725,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2196,Z3428⟩,⟨⟨Z515,(R Z4972 u112 112),Z515,Z515⟩,⟨(R Z1495 u125 125),Z7086,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2421,Z3735⟩,⟨⟨(R Z752 u80 80),(R (R Z5568 u112 112) u120 120),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u102 Z1755 102),(R Z7535 u46 46),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u53 Z2754 53),(R (R Z4010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4735 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,Z6378,Z1113,Z1113⟩,⟨Z2021,(R Z7790 u64 64),Z2021,Z2021⟩,(R Z3232 u64 64)⟩,⟨⟨Z329,(R (R Z4854 u14 14) u78 78),Z329,Z329⟩,⟨Z1313,(R Z6852 u46 46),Z1313,Z1313⟩,Z2233,Z3501⟩,⟨⟨(R u4 Z561 4),(R (R Z5038 u112 112) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,(R Z7144 u64 64),Z1531,Z1531⟩,(R u57 (R u53 Z2525 53) 57),Z3787⟩,⟨⟨(R u65 Z851 65),(R Z5737 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z7642 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2817 53),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4757 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1162 87),(R Z6491 u64 64),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7847 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3317⟩,⟨⟨(R u68 Z373 68),(R (R Z4874 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1344,(R Z6916 u64 64),Z1344,Z1344⟩,(R u124 Z2276 124),Z3593⟩,⟨⟨Z637,(R Z5177 u112 112),Z637,Z637⟩,⟨Z1566,(R Z7247 u64 64),Z1566,Z1566⟩,(R u116 Z2649 116),Z3854⟩,⟨⟨Z917,(R (R Z5822 u109 109) u112 112),Z917,Z917⟩,⟨(R u53 Z1883 53),(R Z7682 u46 46),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2918 57),Z4166⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1182,(R Z6598 u64 64),Z1182,Z1182⟩,Z2163,Z3380⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1436 124),Z6995,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2404,Z3683⟩,⟨⟨(R u16 Z713 16),(R Z5413 u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7367,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2732 53),Z3885⟩,⟨⟨(R u68 Z1008 68),(R Z6026 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1961 102),(R Z7719 u46 46),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u57 Z2955 57),(R (R Z4338 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z6082,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u102 Z1967 102),(R Z7727 u46 46),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z4798 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1209 87),Z6642,(R u87 Z1209 87),(R u87 Z1209 87)⟩,Z2175,Z3390⟩,⟨⟨Z464,(R (R Z4903 u14 14) u78 78),Z464,Z464⟩,⟨Z1470,Z7006,Z1470,Z1470⟩,Z2409,Z3710⟩,⟨⟨Z723,(R (R Z5477 u91 91) u120 120),Z723,Z723⟩,⟨(R u65 Z1698 65),(R Z7396 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2738 117),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4622 u109 109) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z6222,Z1087,Z1087⟩,⟨Z2001,(R (R Z7765 u46 46) u64 64),Z2001,Z2001⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z302 u23 23),(R (R (R Z4819 u14 14) u78 78) u112 112),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R Z1282 u91 91),(R Z6763 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2212,Z3446⟩,⟨⟨(R Z540 u91 91),Z5010,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1500,Z7119,Z1500,Z1500⟩,(R (R Z2448 u109 109) u112 112),Z3756⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z5710 u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1799,(R Z7577 u64 64),Z1799,Z1799⟩,(R u53 Z2762 53),(R (R (R Z4020 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4742 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z6418,Z1119,Z1119⟩,⟨Z2027,(R (R Z7814 u46 46) u64 64),Z2027,Z2027⟩,Z3245⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R Z6878 u46 46),Z1320,Z1320⟩,(R Z2241 u123 123),Z3530⟩,⟨⟨(R u68 Z580 68),(R Z5053 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7169 u46 46) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2560,Z3823⟩,⟨⟨Z885,(R (R Z5770 u112 112) u120 120),Z885,Z885⟩,⟨(R u68 Z1848 68),Z7649,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 (R u87 Z2845 87) 117),(R (R Z4044 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4762 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1167 87),Z6514,(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R u121 Z2112 121),Z3341⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z6929,Z1358,Z1358⟩,Z2308,Z3614⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5339,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1595,(R Z7261 u46 46),Z1595,Z1595⟩,(R u124 (R u116 Z2707 116) 124),Z3874⟩,⟨⟨Z970,(R (R Z5848 u112 112) u120 120),Z970,Z970⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7692,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u57 Z2927 57),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4398,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),Z6126,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1971 102),(R Z7737 u46 46),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R Z6670 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2185 u122 122),Z3417⟩,⟨⟨(R Z488 u78 78),Z4941,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,(R Z7026 u64 64),Z1474,Z1474⟩,Z2413,Z3722⟩,⟨⟨Z745,(R Z5502 u91 91),Z745,Z745⟩,⟨Z1712,Z7513,Z1712,Z1712⟩,(R u117 Z2744 117),(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4658 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z6262,Z1098,Z1098⟩,⟨Z2010,Z7779,Z2010,Z2010⟩,Z3200⟩,⟨⟨Z311,(R (R Z4824 u14 14) u78 78),Z311,Z311⟩,⟨Z1300,(R Z6828 u64 64),Z1300,Z1300⟩,Z2219,Z3472⟩,⟨⟨(R Z545 u91 91),(R Z5022 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1505,Z7131,Z1505,Z1505⟩,(R u16 Z2461 16),Z3762⟩,⟨⟨Z811,(R Z5721 u120 120),Z811,Z811⟩,⟨Z1813,(R Z7604 u64 64),Z1813,Z1813⟩,(R u117 (R u102 Z2787 102) 117),(R (R Z4025 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4746 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z6454,Z1125,Z1125⟩,⟨Z2035,(R Z7833 u46 46),Z2035,Z2035⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4866 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1328,Z6901,Z1328,Z1328⟩,Z2249,Z3570⟩,⟨⟨(R u68 Z592 68),Z5087,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),Z7179,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2585,Z3829⟩,⟨⟨Z901,(R (R Z5792 u109 109) u120 120),Z901,Z901⟩,⟨(R u68 Z1857 68),Z7657,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z2880 u52 52) u64 64),(R (R Z4048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4767 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1175 87),Z6538,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u121 Z2125 121),Z3355⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1366,(R Z6970 u64 64),Z1366,Z1366⟩,(R Z2320 u46 46),Z3635⟩,⟨⟨(R u16 Z706 16),(R (R Z5393 u109 109) u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1608 32),(R Z7286 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2724 53),Z3878⟩,⟨⟨(R u4 Z982 4),Z5958,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z7700,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121),(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4522 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),Z6150,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1975 102),(R Z7753 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4808 u14 14) u78 78) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1251 57),(R Z6686 u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2189,Z3424⟩,⟨⟨Z493,(R (R Z4962 u91 91) u120 120),Z493,Z493⟩,⟨Z1479,(R Z7035 u64 64),Z1479,Z1479⟩,Z2417,Z3729⟩,⟨⟨Z749,(R Z5547 u120 120),Z749,Z749⟩,⟨(R u102 Z1743 102),Z7525,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u117 Z2751 117),(R (R Z3996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4686,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z6358,Z1105,Z1105⟩,⟨Z2014,(R Z7786 u64 64),Z2014,Z2014⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z322,(R (R (R Z4851 u14 14) u78 78) u109 109),Z322,Z322⟩,⟨Z1310,Z6839,Z1310,Z1310⟩,Z2226,Z3493⟩,⟨⟨(R u4 Z555 4),(R (R Z5032 u109 109) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1513 32),Z7139,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2507,Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5731 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z7637,Z1817,Z1817⟩,(R u53 Z2807 53),(R (R Z4031 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4752 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1157 87),(R Z6478 u46 46),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2052 u38 38),(R Z7841 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u68 Z366 68),(R (R Z4870 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),Z6908,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2268 u60 60),Z3586⟩,⟨⟨(R Z621 u14 14),(R Z5161 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1560 32),Z7220,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2635 u52 52),Z3835⟩,⟨⟨Z914,(R Z5813 u120 120),Z914,Z914⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z7672 u64 64),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R (R Z2885 u52 52) u64 64),Z4134⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4789 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1179 87),(R Z6566 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2151,Z3373⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),Z6989,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2401,Z3647⟩,⟨⟨(R u16 Z710 16),(R Z5401 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z7352 u64 64),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R u53 Z2728 53),Z3882⟩,⟨⟨(R u68 Z1002 68),Z5998,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1955 102),(R Z7711 u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u57 Z2952 57),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),Z6202,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R Z7758 u64 64),Z1984,Z1984⟩,Z3158⟩,⟨⟨(R u102 Z264 102),(R (R Z4815 u14 14) u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 Z1270 121),Z6734,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2197,Z3430⟩,⟨⟨Z518,(R Z4975 u120 120),Z518,Z518⟩,⟨(R Z1496 u125 125),Z7087,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2444,Z3737⟩,⟨⟨(R Z753 u80 80),(R Z5570 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1762,Z7536,Z1762,Z1762⟩,(R u53 Z2755 53),(R (R Z4012 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,Z6382,Z1114,Z1114⟩,⟨Z2023,(R Z7791 u46 46),Z2023,Z2023⟩,(R Z3233 u64 64)⟩,⟨⟨Z334,(R (R (R Z4855 u14 14) u78 78) u120 120),Z334,Z334⟩,⟨Z1315,(R Z6855 u64 64),Z1315,Z1315⟩,(R Z2236 u123 123),Z3503⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5040 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1533,(R Z7162 u64 64),Z1533,Z1533⟩,(R u121 (R u117 Z2538 117) 121),Z3789⟩,⟨⟨(R u65 Z854 65),Z5746,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z7643,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2818 53),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4758 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1163 87),Z6494,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2083,(R (R Z7850 u46 46) u64 64),Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u68 Z379 68),(R (R Z4875 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,Z6920,Z1346,Z1346⟩,(R u124 Z2278 124),Z3594⟩,⟨⟨Z639,(R Z5179 u120 120),Z639,Z639⟩,⟨Z1569,Z7251,Z1569,Z1569⟩,(R Z2665 u123 123),Z3861⟩,⟨⟨(R Z938 u23 23),(R (R Z5833 u109 109) u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1885 53),(R (R Z7684 u46 46) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2920 57),Z4170⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4793 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R Z6626 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2164,Z3382⟩,⟨⟨Z436,(R (R Z4896 u14 14) u78 78),Z436,Z436⟩,⟨(R (R Z1441 u91 91) u96 96),Z6996,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2405,Z3684⟩,⟨⟨(R u16 Z714 16),(R Z5414 u120 120),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1659,(R Z7369 u64 64),Z1659,Z1659⟩,(R u53 Z2734 53),Z3886⟩,⟨⟨(R u68 Z1010 68),Z6058,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1963 102),Z7720,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2956 57),(R Z4346 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,(R Z6098 u64 64),Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R (R Z7729 u46 46) u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1211 87),Z6654,(R u87 Z1211 87),(R u87 Z1211 87)⟩,Z2177,Z3412⟩,⟨⟨Z476,Z4907,Z476,Z476⟩,⟨Z1471,(R Z7008 u64 64),Z1471,Z1471⟩,Z2410,Z3713⟩,⟨⟨Z742,(R Z5480 u91 91),Z742,Z742⟩,⟨(R u65 Z1700 65),Z7502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4626 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6238,Z1088,Z1088⟩,⟨Z2007,(R Z7767 u64 64),Z2007,Z2007⟩,(R Z3183 u46 46)⟩,⟨⟨Z303,(R (R Z4820 u14 14) u78 78),Z303,Z303⟩,⟨Z1288,Z6803,Z1288,Z1288⟩,Z2215,Z3469⟩,⟨⟨Z541,(R Z5017 u120 120),Z541,Z541⟩,⟨(R u32 Z1501 32),Z7122,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R (R Z2449 u109 109) u112 112),Z3758⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z5713 u120 120),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1802,Z7591,Z1802,Z1802⟩,(R u117 Z2784 117),(R (R (R Z4022 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,Z6430,Z1121,Z1121⟩,⟨Z2028,(R Z7822 u64 64),Z2028,Z2028⟩,Z3246⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1322,(R (R Z6880 u46 46) u64 64),Z1322,Z1322⟩,Z2242,Z3531⟩,⟨⟨(R u68 Z581 68),Z5056,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7171 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2580,Z3826⟩,⟨⟨Z895,(R Z5784 u120 120),Z895,Z895⟩,⟨(R u68 Z1851 68),(R Z7651 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2846 117),(R (R Z4045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4763 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1169 87),(R Z6518 u46 46),(R u87 Z1169 87),(R u87 Z1169 87)⟩,(R u121 Z2117 121),Z3351⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R Z6931 u64 64),Z1361,Z1361⟩,(R Z2316 u46 46),Z3615⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5369 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u87 Z1599 87),Z7262,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R (R u116 Z2715 116) u120 120),Z3875⟩,⟨⟨(R u4 Z973 4),(R (R Z5849 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7693 u46 46),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z2928 57),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4406 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6130,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u102 Z1972 102),Z7738,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z219 65),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z6674 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2186 u122 122),Z3418⟩,⟨⟨Z490,(R Z4945 u112 112),Z490,Z490⟩,⟨Z1475,(R Z7027 u46 46),Z1475,Z1475⟩,Z2414,Z3725⟩,⟨⟨Z746,(R (R Z5504 u91 91) u120 120),Z746,Z746⟩,⟨Z1726,Z7514,Z1726,Z1726⟩,(R u117 Z2745 117),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4669 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z6270,Z1100,Z1100⟩,⟨Z2011,Z7782,Z2011,Z2011⟩,Z3204⟩,⟨⟨(R u87 Z315 87),(R (R Z4825 u14 14) u78 78),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1302,Z6829,Z1302,Z1302⟩,Z2220,Z3475⟩,⟨⟨(R u4 Z548 4),(R Z5025 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,(R Z7133 u46 46),Z1507,Z1507⟩,(R u16 Z2463 16),Z3763⟩,⟨⟨(R u1 Z814 1),Z5724,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z7622 u64 64),Z1814,Z1814⟩,(R u117 Z2788 117),(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,Z6462,Z1126,Z1126⟩,⟨Z2036,(R Z7836 u64 64),Z2036,Z2036⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4867 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1331,Z6904,Z1331,Z1331⟩,Z2264,Z3574⟩,⟨⟨Z599,(R Z5108 u112 112),Z599,Z599⟩,⟨(R u32 Z1556 32),(R Z7184 u46 46),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u116 Z2602 116),Z3830⟩,⟨⟨Z908,(R Z5795 u109 109),Z908,Z908⟩,⟨(R u68 Z1859 68),(R Z7659 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2881 u52 52) u64 64),Z4116⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1176 87),Z6542,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R Z2131 u109 109),Z3357⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z6973,Z1394,Z1394⟩,Z2321,Z3637⟩,⟨⟨(R u16 Z707 16),(R Z5397 u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z7289 u46 46) u64 64),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,(R u53 Z2725 53),Z3879⟩,⟨⟨(R u4 Z984 4),Z5966,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1951 102),(R Z7701 u46 46),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2944 121),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4538 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z6154 u46 46),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z1976 102),Z7754,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 Z1253 57),(R (R Z6698 u46 46) u64 64),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2191,Z3425⟩,⟨⟨Z512,(R Z4964 u91 91),Z512,Z512⟩,⟨Z1481,Z7042,Z1481,Z1481⟩,Z2418,Z3732⟩,⟨⟨Z750,(R Z5555 u120 120),Z750,Z750⟩,⟨(R u102 Z1744 102),(R Z7527 u46 46),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4714 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z6362,Z1108,Z1108⟩,⟨Z2018,(R Z7787 u46 46),Z2018,Z2018⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u87 Z323 87),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1311,Z6845,Z1311,Z1311⟩,Z2228,Z3495⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z5034 u109 109),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1515 32),(R Z7141 u46 46),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3784⟩,⟨⟨(R u65 Z843 65),(R (R Z5734 u112 112) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z7638,Z1818,Z1818⟩,(R u53 Z2808 53),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1158 87),(R Z6489 u64 64),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2056 u38 38),(R Z7843 u46 46),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z4871 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u122 122),(R Z6913 u46 46),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u124 Z2271 124),Z3589⟩,⟨⟨(R Z622 u14 14),(R (R Z5168 u109 109) u120 120),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1563 32),Z7229,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2639,Z3837⟩,⟨⟨Z915,(R (R (R Z5819 u109 109) u112 112) u120 120),Z915,Z915⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z7677 u64 64),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u57 Z2914 57),Z4150⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4790 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),Z6570,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R Z2159 u46 46),Z3375⟩,⟨⟨(R u65 Z428 65),(R (R Z4892 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u60 60),(R Z6991 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2402,Z3651⟩,⟨⟨(R u16 Z711 16),Z5407,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z7353,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R u53 Z2729 53),Z3883⟩,⟨⟨(R u68 Z1004 68),Z6006,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1957 102),Z7715,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2953 57),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4590 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),Z6206,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R Z7759 u46 46),Z1986,Z1986⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u102 Z270 102),(R (R Z4816 u14 14) u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u121 Z1271 121),Z6740,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2198,Z3441⟩,⟨⟨Z523,Z4977,Z523,Z523⟩,⟨(R Z1497 u125 125),Z7089,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2445,Z3738⟩,⟨⟨(R Z754 u80 80),(R Z5582 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,(R Z7538 u64 64),Z1765,Z1765⟩,(R u53 Z2757 53),(R (R Z4014 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4737 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R Z6398 u64 64),Z1115,Z1115⟩,⟨Z2024,(R (R Z7793 u46 46) u64 64),Z2024,Z2024⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z4857 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R Z6870 u46 46),Z1316,Z1316⟩,(R Z2238 u123 123),Z3505⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5041 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1535,Z7164,Z1535,Z1535⟩,(R u121 (R u117 Z2544 117) 121),Z3801⟩,⟨⟨Z859,(R Z5748 u120 120),Z859,Z859⟩,⟨(R u4 Z1831 4),Z7646,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2820 53),(R (R Z4041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4759 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1164 87),Z6502,(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R u57 Z2086 57),Z3331⟩,⟨⟨(R Z384 u80 80),(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1347,Z6921,Z1347,Z1347⟩,(R u124 Z2282 124),Z3595⟩,⟨⟨(R Z646 u78 78),(R Z5183 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1572,Z7252,Z1572,Z1572⟩,(R u124 (R u116 Z2694 116) 124),Z3866⟩,⟨⟨(R Z940 u23 23),(R (R Z5834 u109 109) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1887 53),(R Z7686 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2921 57),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4794 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),Z6630,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2166,Z3384⟩,⟨⟨Z440,(R (R Z4897 u14 14) u78 78),Z440,Z440⟩,⟨Z1447,(R Z6997 u46 46),Z1447,Z1447⟩,Z2406,Z3686⟩,⟨⟨(R u16 Z715 16),Z5417,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u1 Z1663 1),(R Z7387 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z6062,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u102 Z1964 102),(R Z7722 u64 64),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u57 Z3010 57),(R (R Z4354 u91 91) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26313 ok26313)
