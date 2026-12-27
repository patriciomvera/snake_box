import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6711574535) (lf 90117) (lf 90117)) (node (lf 12550758563) (lf 17046683748) (lf 12550758563) (lf 12550758563)) (node (lf 9076770979996205891734) (lf 6789194529629104635916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050138345532) (lf 990896377800671292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2885787659) (lf 810742497637990444) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740197) (lf 9298240003512342544486) (lf 101716973740197) (lf 101716973740197)) (node (lf 811043) (lf 8191345238716696985614) (lf 811043) (lf 811043)) (lf 3424565)) (node (node (lf 3691175955) (lf 139650057355316) (lf 3691175955) (lf 3691175955)) (node (lf 12752191664) (lf 1044959918455324698) (lf 12752191664) (lf 12752191664)) (node (lf 1958091) (lf 90170020102166) (lf 1958091) (lf 1958091)) (lf 3424615)) (node (node (lf 158331889188880) (lf 1135033558256894006) (lf 158331889188880) (lf 158331889188880)) (node (lf 5436383245) (lf 127558583386172) (lf 5436383245) (lf 5436383245)) (node (lf 2056439) (lf 936857579513495584) (lf 2056439) (lf 2056439)) (lf 12080685108))) (node (node (node (lf 1335435) (lf 117656804687958) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1144034160575987796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 7674512145478718750734) (lf 1794139) (lf 1794139)) (node (lf 1148555360443547838) (lf 120959030493246) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 139279) (lf 117659287601196) (lf 139279) (lf 139279)) (node (lf 93696104730988573316399126) (lf 1022421578413490188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 128108608413863) (lf 936830091722489876) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 5972959257) (lf 9371927873127721943092) (lf 5972959257) (lf 5972959257)) (node (lf 6778691653) (lf 1859616) (lf 6778691653) (lf 6778691653)) (node (lf 8389500973) (lf 8560226081394077073430) (lf 8389500973) (lf 8389500973)) (lf 3473779)) (node (node (lf 88255274414891845003001860) (lf 963872580610719802) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107619411) (lf 15235334214) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 8560081973902582349860) (lf 8523817079) (lf 8523817079)) (lf 102263507337270))) (node (node (node (lf 188423) (lf 136348368306276) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 8855419057754612645974) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 7231817309306648477710) (lf 1810525) (lf 1810525)) (lf 3260685)) (node (node (lf 9731956877) (lf 981879283478380588) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 124804502126612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642313) (lf 972858889278554132) (lf 66528037642313) (lf 66528037642313)) (lf 3244369)) (node (node (lf 14698373275) (lf 102260219002934) (lf 14698373275) (lf 14698373275)) (node (lf 5436416071) (lf 1022425978204897318) (lf 5436416071) (lf 5436416071)) (node (lf 139654084813030) (lf 90170288537626) (lf 139654084813030) (lf 139654084813030)) (lf 3506557)) (node (node (lf 126455112851590) (lf 1135009369001066554) (lf 126455112851590) (lf 126455112851590)) (node (lf 51132995510293) (lf 15235514460) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050661371723990) (lf 120957285662756) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 12483354682))) (node (node (node (lf 1384583) (lf 1144046255673950320) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 8855473103149164445786) (lf 12550840499) (lf 12550840499)) (node (lf 17114587351) (lf 91268994875406) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 10403111059) (lf 1135006070465806388) (lf 10403111059) (lf 10403111059)) (node (lf 1423205656064114740) (lf 1022408384944848918) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 892971) (lf 8117261029244364079126) (lf 892971) (lf 892971)) (lf 3359067)) (node (node (lf 2214780943) (lf 136347495596086) (lf 2214780943) (lf 2214780943)) (node (lf 14564335817) (lf 15235153968) (lf 14564335817) (lf 14564335817)) (node (lf 8892402629997261095088) (lf 11140382752) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 94563637493767)) (node (node (lf 15637749927) (lf 17046683732) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038389123694614) (lf 82472767504396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521802424) (lf 8560118009296671146032) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 15436128358)))) (node (node (node (node (lf 286731) (lf 136348368306260) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 101164465455116) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105000128732) (lf 990899676335603772) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 13624254603) (lf 94563637575724) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 9372081023002843512934) (lf 134702591025317) (lf 134702591025317)) (node (lf 59930430971941) (lf 127552879132686) (lf 59930430971941) (lf 59930430971941)) (lf 3424567)) (node (node (lf 963853893275631750) (lf 1035926877187506228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752191664) (lf 124805710135328) (lf 12752191664) (lf 12752191664)) (node (lf 2056363) (lf 8191183113528157863958) (lf 2056363) (lf 2056363)) (lf 3391851)) (node (node (lf 87650737709102135901454371) (lf 1135043453861691446) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12249124504285802479628) (lf 1022431477373730878) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2056419) (lf 14496235552) (lf 2056419) (lf 2056419)) (lf 98965106884660))) (node (node (node (lf 1597603) (lf 1080981567373705302) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 138546787418196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 104576584825608357357961242) (lf 6789077437138304417806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 120959433146436) (lf 3227907) (lf 3227907))) (node (node (lf 9597698182) (lf 139649520484396) (lf 9597698182) (lf 9597698182)) (node (lf 66524279136281) (lf 16845471756) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870068535266394278) (lf 9932374036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277117)) (node (node (lf 14563877015) (lf 1135006070466183220) (lf 14563877015) (lf 14563877015)) (node (lf 13423386756) (lf 1022418281489170468) (lf 13423386756) (lf 13423386756)) (node (lf 16980484269) (lf 8191345243114743496726) (lf 16980484269) (lf 16980484269)) (lf 3375481)) (node (node (lf 774711505958748292) (lf 1116994970223018042) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430134467) (lf 13959454800) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 7674674287159932289060) (lf 8523800679) (lf 8523800679)) (lf 119855693643830))) (node (node (node (lf 1237127) (lf 138547525812324) (lf 1237127) (lf 1237127)) (node (lf 11216124826914660876304) (lf 8855473100950141190230) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8389369941) (lf 747675606019473422) (lf 8389369941) (lf 8389369941)) (lf 3227925)) (node (node (lf 14026940557) (lf 1135001672419672108) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 1022418280415428628) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904835915977) (lf 104463537258516) (lf 136904835915977) (lf 136904835915977)) (lf 3424597)) (node (node (lf 14832328845) (lf 1135009369000722486) (lf 14832328845) (lf 14832328845)) (node (lf 5973286981) (lf 1022438072832983078) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992464) (lf 855768595756974106) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408255)) (node (node (lf 3288670247) (lf 9298239979323086733370) (lf 3288670247) (lf 3288670247)) (node (lf 12544200349672429617172) (lf 16846225512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1693419988264484952) (lf 101166210285606) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1035930177802911802))) (node (node (node (lf 1384581) (lf 1135043454465704056) (lf 1384581) (lf 1384581)) (node (lf 12550824083) (lf 9372026973210245202010) (lf 12550824083) (lf 12550824083)) (node (lf 14967087313) (lf 855761998687207438) (lf 14967087313) (lf 14967087313)) (lf 3162407)) (node (node (lf 14161240211) (lf 7896044232040197341236) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 1022425977131155478) (lf 4228341815) (lf 4228341815)) (node (lf 909355) (lf 747680004065984534) (lf 909355) (lf 909355)) (lf 3490139)) (node (node (lf 6375612431) (lf 1035945568885194806) (lf 6375612431) (lf 6375612431)) (node (lf 1663051) (lf 1022431476971077688) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 104457765879840) (lf 974947) (lf 974947)) (lf 1035922481221517356)) (node (node (lf 12416589993) (lf 136353804124246) (lf 12416589993) (lf 12416589993)) (node (lf 122610110881943) (lf 999876089398689804) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 107763951239216) (lf 1024123) (lf 1024123)) (lf 16644087928)))) (node (node (node (node (lf 1204357) (lf 138547391594580) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 139654620758136) (lf 33538393350157) (lf 33538393350157)) (node (lf 12691900403601495359512) (lf 114358605185036) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 990910671452045372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476885643) (lf 1144008871808253996) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319140) (lf 9372081032898448162936) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 13134568224772871192612) (lf 6789077440436839301140) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211577)) (node (node (lf 1677910037) (lf 8043744285419708792884) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 6644269088) (lf 13356277955) (lf 13356277955)) (node (lf 7584194661) (lf 999881586957058070) (lf 7584194661) (lf 7584194661)) (lf 3375473)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 7583965201) (lf 1044959921273897028) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 14898937888) (lf 1859763) (lf 1859763)) (lf 1035926879268028468))) (node (node (node (lf 172037) (lf 1080983766262743130) (lf 172037) (lf 172037)) (node (lf 1062946280693858444) (lf 1144040757645852756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610379350171) (lf 7305586271203111387150) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 120960238452816) (lf 3383707) (lf 3383707))) (node (node (lf 3288473615) (lf 1080958476085788716) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 124804099473422) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243941) (lf 90169885884436) (lf 62129454243941) (lf 62129454243941)) (lf 3260741)) (node (node (lf 1269787) (lf 9298194940028278063156) (lf 1269787) (lf 1269787)) (node (lf 12027736550504451858438) (lf 1022431475628900388) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8523751535) (lf 127553416003606) (lf 8523751535) (lf 8523751535)) (lf 3473785)) (node (node (lf 1368103) (lf 9298122885732774887482) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 1022439175700070488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 882795691481989156) (lf 7986798647) (lf 7986798647)) (lf 126452897726518))) (node (node (node (lf 335879) (lf 1117019160351539302) (lf 335879) (lf 335879)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 2072797) (lf 882783596853854222) (lf 2072797) (lf 2072797)) (lf 3162391)) (node (node (lf 1543675923) (lf 9298276000423524368428) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 1022431474555158548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117024664621465768) (lf 108861583835156) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408215)) (node (node (lf 14765211796) (lf 14630469686) (lf 14765211796) (lf 14765211796)) (node (lf 7047159881) (lf 16845684774) (lf 7047159881) (lf 7047159881)) (node (lf 132507192074417) (lf 114359544709146) (lf 132507192074417) (lf 132507192074417)) (lf 3539327)) (node (node (lf 3825541157) (lf 9372080998813587701818) (lf 3825541157) (lf 3825541157)) (node (lf 65427317923927) (lf 7674485122781442850828) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905775456473) (lf 7231979452087373643814) (lf 136905775456473) (lf 136905775456473)) (lf 1135009369605242938))) (node (node (node (lf 1646737) (lf 1144052852743716988) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 1135033558256894052) (lf 33538930286629) (lf 33538930286629)) (node (lf 122060556402896) (lf 8117423154432903200782) (lf 122060556402896) (lf 122060556402896)) (lf 3457325)) (node (node (lf 10182836929063844724740) (lf 9297996781644673400884) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 1022439171270885398) (lf 8523341883) (lf 8523341883)) (node (lf 109412288176133264657432618) (lf 882787994900365334) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375461)) (node (node (lf 6375563287) (lf 119853479051318) (lf 6375563287) (lf 6375563287)) (node (lf 14698504331) (lf 12348842040) (lf 14698504331) (lf 14698504331)) (node (lf 811059) (lf 990896377800671264) (lf 811059) (lf 811059)) (lf 1135001673023848492)) (node (node (lf 368683) (lf 126458467762266) (lf 368683) (lf 368683)) (node (lf 122609976631447) (lf 738667308729532428) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 122057602613296) (lf 2072827) (lf 2072827)) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 139646903238740) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 1144031961552699476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564384921) (lf 5534689832924518449166) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 15570108476) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9887652990688889487364) (lf 837764095402262572) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098979476296204436) (lf 1022408384273760268) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 57731273252903) (lf 693635708623208468) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 2214797333) (lf 981883681524891700) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 124809065988128) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 8117423158830949711894) (lf 8389501029) (lf 8389501029)) (lf 3482023)) (node (node (lf 55528894308389) (lf 131953878499386) (lf 55528894308389) (lf 55528894308389)) (node (lf 131955422724240) (lf 1022435875957178438) (lf 131955422724240) (lf 131955422724240)) (node (lf 16712114357) (lf 7674593222366639472676) (lf 16712114357) (lf 16712114357)) (lf 1135006071070359604))) (node (node (node (lf 1220741) (lf 126452897726564) (lf 1220741) (lf 1220741)) (node (lf 11142328850567661961254) (lf 1135043453861691476) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 9224371956933029675162) (lf 82472901722126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 122060555403356) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 8043744281021662281772) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 9530269710) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227529) (lf 7674674278363839266836) (lf 62129454227529) (lf 62129454227529)) (lf 3440973)) (node (node (lf 12550627475) (lf 9372026952319524274228) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1022413883576811558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1040495) (lf 990876586591125530) (lf 1040495) (lf 1040495)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 9298140900131284402234) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734814781461) (lf 16846094424) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 104464611000356) (lf 16712130775) (lf 16712130775)) (lf 139646432886789))) (node (node (node (lf 79791760605869320014184452) (lf 1144040758115811430) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1080983764853358682) (lf 1466419) (lf 1466419)) (node (lf 8523604059) (lf 1044913185855111182) (lf 8523604059) (lf 8523604059)) (lf 3244321)) (node (node (lf 10134659219) (lf 98961684086836) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 16845537300) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664621220008) (lf 693636808134836246) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227993)) (node (node (lf 2214813719) (lf 16912449590) (lf 2214813719) (lf 2214813719)) (node (lf 15638012103) (lf 1022431476434206768) (lf 15638012103) (lf 15638012103)) (node (lf 132507057660081) (lf 127553684439066) (lf 132507057660081) (lf 132507057660081)) (lf 837764097616855084)) (node (node (lf 7046897705) (lf 15435874388) (lf 7046897705) (lf 7046897705)) (node (lf 65427317907527) (lf 81373255860236) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641107641) (lf 122056931524646) (lf 136905641107641) (lf 136905641107641)) (lf 14362402902))) (node (node (node (lf 7379454317793767374980) (lf 6862999537914772619308) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363464596172608782372) (lf 1135043453861691492) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14765719760) (lf 8560181040999756775438) (lf 14765719760) (lf 14765719760)) (lf 3440943)) (node (node (lf 12147925139) (lf 119858847760436) (lf 12147925139) (lf 12147925139)) (node (lf 1040447) (lf 16845553686) (lf 1040447) (lf 1040447)) (node (lf 1941707) (lf 1044917583901622294) (lf 1941707) (lf 1941707)) (lf 3506533)) (node (node (lf 4228046863) (lf 1144034160575987766) (lf 4228046863) (lf 4228046863)) (node (lf 6241738821) (lf 124807723647036) (lf 6241738821) (lf 6241738821)) (node (lf 2056437) (lf 936856480001851424) (lf 2056437) (lf 2056437)) (lf 1144008871808172039)) (node (node (lf 3959775267) (lf 139652607492186) (lf 3959775267) (lf 3959775267)) (node (lf 135804116066455) (lf 747674507984289804) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 107764488110136) (lf 2072701) (lf 2072701)) (lf 117656804573268))))) (node (node (node (node (node (lf 155655) (lf 126452763508820) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 131956831289446) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061472918) (lf 8560081960708442816524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585126035516) (lf 999903577189630012) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 9597722763) (lf 9150395803058917769260) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 9372026979807314968678) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892579) (lf 120955809267726) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 5838921751) (lf 963869282075836468) (lf 5838921751) (lf 5838921751)) (node (lf 12752191664) (lf 15234973722) (lf 12752191664) (lf 12752191664)) (node (lf 1958059) (lf 7010510428015306260502) (lf 1958059) (lf 1958059)) (lf 3457383)) (node (node (lf 1335331) (lf 1144040757645852726) (lf 1335331) (lf 1335331)) (node (lf 6241787917) (lf 811068) (lf 6241787917) (lf 6241787917)) (node (lf 2023651) (lf 13288128544) (lf 2023651) (lf 2023651)) (lf 12080701492))) (node (node (node (lf 1597579) (lf 1035945570965700694) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 126450683117652) (lf 130304007577765) (lf 130304007577765)) (node (lf 52233044189267) (lf 8117234003248553295886) (lf 52233044189267) (lf 52233044189267)) (node (lf 1148555359906676926) (lf 122058542137406) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 79174434898054) (lf 11543543852) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515577) (lf 1130511268005314572) (lf 1515577) (lf 1515577)) (node (lf 131407143297191) (lf 972858889278324756) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 5973155865) (lf 1035926877187637300) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115941660810297348) (lf 2056224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892973) (lf 114359276273686) (lf 892973) (lf 892973)) (lf 3506547)) (node (node (lf 88255274414894044227608580) (lf 981886979388637242) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107586627) (lf 16845946950) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 96768029491236) (lf 8121147495) (lf 8121147495)) (lf 102263641554998))) (node (node (node (lf 319495) (lf 136347495727111) (lf 319495) (lf 319495)) (node (lf 3288702993) (lf 9298140915524447191126) (lf 3288702993) (lf 3288702993)) (node (lf 6241869909) (lf 8117261024846317568014) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 11879456911) (lf 8855419034664868462636) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 1022407285298987028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108807456308923179341512744) (lf 990873288056471572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260753)) (node (node (lf 981886983751221386) (lf 963872580610506806) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 1130512369261789222) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 91269800181786) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 126455045701766) (lf 1144016568390025274) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544200349672429731908) (lf 14898978910) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 6789194543922755797030) (lf 2039929) (lf 2039929)) (lf 102263507550266))) (node (node (node (lf 1646727) (lf 1144046255204073479) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 9298194960918998990938) (lf 12148170915) (lf 12148170915)) (node (lf 140202699612375) (lf 96766553096206) (lf 140202699612375) (lf 140202699612375)) (lf 3260709)) (node (node (lf 12013723795) (lf 1144013269854765108) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114732) (lf 1130494776001740822) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 909411) (lf 8191048005539336503318) (lf 909411) (lf 909411)) (lf 3391835)) (node (node (lf 4228128791) (lf 138546787287094) (lf 4228128791) (lf 4228128791)) (node (lf 15638077641) (lf 16845766704) (lf 15638077641) (lf 15638077641)) (node (lf 1085498367919390896) (lf 11811553312) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94567060373548)) (node (node (lf 11879653541) (lf 119861129461846) (lf 11879653541) (lf 11879653541)) (node (lf 122610110882003) (lf 84671790792716) (lf 122610110882003) (lf 122610110882003)) (node (lf 1121531562716496056) (lf 990888681219260464) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 15436144742)))) (node (node (node (node (lf 548883) (lf 136347495596039) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 138554572243056) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603545) (lf 9395732492) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105000063196) (lf 1044942872669356092) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10403045515) (lf 981879282806997036) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 9298276037806919712880) (lf 134702591025301) (lf 134702591025301)) (node (lf 57731139018789) (lf 5682272796012252938260) (lf 57731139018789) (lf 57731139018789)) (lf 3473719)) (node (node (lf 963853893275631750) (lf 1080962874132299828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1507504) (lf 96763667415072) (lf 1507504) (lf 1507504)) (node (lf 1663147) (lf 101165136543766) (lf 1663147) (lf 1663147)) (lf 3457387)) (node (node (lf 11208532131) (lf 1144050653250650166) (lf 11208532131) (lf 11208532131)) (node (lf 12249124504285399777292) (lf 12751495230) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056403) (lf 999920069864292384) (lf 2056403) (lf 2056403)) (lf 98964972798004))) (node (node (node (lf 7158066364012550996100) (lf 1144031962157006934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 139646433263700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357895706) (lf 675618013457858574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 122058944790596) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 963864884029325356) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 1022399588314824718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8781695141208057757862) (lf 7231862348601457147924) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 12416393365) (lf 1144013269855141940) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 124805576097828) (lf 1630279) (lf 1630279)) (node (lf 138554573168812) (lf 120956346138646) (lf 138554573168812) (lf 138554573168812)) (lf 3408249)) (node (node (lf 810740302977712260) (lf 1135009369000935482) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430134419) (lf 15235416144) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 8560118002699601379364) (lf 8523800663) (lf 8523800663)) (lf 119855827861558))) (node (node (node (lf 1368199) (lf 139646903238756) (lf 1368199) (lf 1368199)) (node (lf 11879686313) (lf 9298194958719975735382) (lf 11879686313) (lf 11879686313)) (node (lf 16980353243) (lf 828740400520101902) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 14027202705) (lf 1144008871808630828) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 124804502355988) (lf 105015911211163) (lf 105015911211163)) (node (lf 136905372803273) (lf 7305793440084505690132) (lf 136905372803273) (lf 136905372803273)) (lf 3473749)) (node (node (lf 14832279693) (lf 1144016568389681206) (lf 14832279693) (lf 14832279693)) (node (lf 7047028805) (lf 1130525563401519142) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 10335256602) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441023)) (node (node (lf 3825541159) (lf 9372026955618059157562) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 639588115048153100) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484920) (lf 855775192826740774) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 1035930177937129530))) (node (node (node (lf 1646725) (lf 1135043453861691399) (lf 1646725) (lf 1646725)) (node (lf 1482805) (lf 9298276025712291807322) (lf 1482805) (lf 1482805)) (node (lf 14967054545) (lf 990869989521588238) (lf 14967054545) (lf 14967054545)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 8043618184630142189620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1022435872735952918) (lf 69823216705591) (lf 69823216705591)) (node (lf 811083) (lf 828744798566613014) (lf 811083) (lf 811083)) (lf 3539291)) (node (node (lf 6375858209) (lf 1080981565829988406) (lf 6375858209) (lf 6375858209)) (node (lf 745547) (lf 1022435875017654328) (lf 745547) (lf 745547)) (node (lf 974931) (lf 120952453562400) (lf 974931) (lf 974931)) (lf 1035922481355735084)) (node (node (lf 15637815465) (lf 138552827412566) (lf 15637815465) (lf 15637815465)) (node (lf 135804250415303) (lf 9395503116) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 114361021104176) (lf 1040507) (lf 1040507)) (lf 16643981319)))) (node (node (node (node (lf 1335429) (lf 138546787287047) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 139654889193596) (lf 33538124849165) (lf 33538124849165)) (node (lf 12691900403601361141784) (lf 118756651761676) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902398014) (lf 14496235580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13624369291) (lf 102266124582956) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 1022395190134030348) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892455) (lf 7674521155976508391444) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 2214797335) (lf 8855401024664405458996) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 15234203680) (lf 13624729795) (lf 13624729795)) (node (lf 8389533805) (lf 10066821142) (lf 8389533805) (lf 8389533805)) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513271052884049936) (lf 15235317828) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1728691) (lf 15570108448) (lf 1728691) (lf 1728691)) (lf 1035926879402246196))) (node (node (node (lf 303109) (lf 1135026961925505114) (lf 303109) (lf 303109)) (node (lf 4228259879) (lf 1117024657037197396) (lf 4228259879) (lf 4228259879)) (node (lf 122610245066907) (lf 8117243010447808053262) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 122059750096976) (lf 3178761) (lf 3178761))) (node (node (lf 5435957263) (lf 1116987273641623596) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 1022408384407977998) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755045) (lf 7010510426915794632724) (lf 66527500755045) (lf 66527500755045)) (lf 3162439)) (node (node (lf 6107389979) (lf 9371981916323250487348) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 1044959919126413348) (lf 127008023060679) (lf 127008023060679)) (node (lf 925807) (lf 828746997589868570) (lf 925807) (lf 925807)) (lf 3187075)) (node (node (lf 3691323431) (lf 9371909862027747311674) (lf 3691323431) (lf 3691323431)) (node (lf 51133264076883) (lf 1044959922616074328) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 936838887815741476) (lf 7986667575) (lf 7986667575)) (lf 131950321729590))) (node (node (node (lf 598023) (lf 1117019160485757030) (lf 598023) (lf 598023)) (node (lf 16174686377) (lf 9298276023513268551766) (lf 16174686377) (lf 16174686377)) (node (lf 1826911) (lf 936826793187606542) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 1812111379) (lf 9372062976718496792620) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 1022435872601735188) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1080992019110232232) (lf 114359142055956) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599)) (node (node (lf 14765211788) (lf 819254) (lf 14765211788) (lf 14765211788)) (node (lf 13490512069) (lf 96763667513392) (lf 13490512069) (lf 13490512069)) (node (lf 132507191877809) (lf 120956614574106) (lf 132507191877809) (lf 132507191877809)) (lf 8925921287)) (node (node (lf 7046766629) (lf 14362001492) (lf 7046766629) (lf 7046766629)) (node (lf 52232775720983) (lf 78074720927756) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 104464745218086) (lf 136905775325369) (lf 136905775325369)) (lf 1144016568860000314))) (node (node (node (lf 1384601) (lf 1144052852273938439) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 1144040757645852772) (lf 33538930286613) (lf 33538930286613)) (node (lf 14899970264) (lf 8191210130727875624974) (lf 14899970264) (lf 14899970264)) (lf 3522861)) (node (node (lf 10182981044251920580612) (lf 9371783757939645825076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 1044959918186889238) (lf 516151) (lf 516151)) (node (lf 1958125) (lf 972859988789952534) (lf 1958125) (lf 1958125)) (lf 3391845)) (node (node (lf 4228079631) (lf 1035947767908483126) (lf 4228079631) (lf 4228079631)) (node (lf 119860392116362) (lf 15235219512) (lf 119860392116362) (lf 119860392116362)) (node (lf 679987) (lf 999903577189629984) (lf 679987) (lf 679987)) (lf 1135001673158066220)) (node (node (lf 3020251171) (lf 131956025983066) (lf 3020251171) (lf 3020251171)) (node (lf 118211661586583) (lf 7231862344203410636812) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 936849882932019256) (lf 2089211) (lf 2089211)) (lf 17046741118)))) (node (node (node (node (lf 1335431) (lf 139646433132551) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1080983764853276756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16711885001) (lf 5682263785514463297550) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 107764890763326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11610988683) (lf 9297996777246626889772) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 1022413881831981068) (lf 31339772698647) (lf 31339772698647)) (node (lf 108203214782563847118798886) (lf 747678904554356756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803)) (node (node (lf 3825410069) (lf 8855419039062914973748) (lf 3825410069) (lf 3825410069)) (node (lf 6778560579) (lf 122052435230752) (lf 6778560579) (lf 6778560579)) (node (lf 893029) (lf 8191210135125922136086) (lf 893029) (lf 893029)) (lf 3359091)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 1022438074980466758) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 8560036937906308562980) (lf 16980549813) (lf 16980549813)) (lf 1135006070465789959))) (node (node (node (lf 1351813) (lf 131950321729636) (lf 1351813) (lf 1351813)) (node (lf 11142328850567661961230) (lf 1144050653250650196) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 9224371956933029609626) (lf 693632410088325134) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 127558113624156) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 963864884968865836) (lf 3288604689) (lf 3288604689)) (node (lf 1116994424494424216) (lf 15234875406) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454227497) (lf 101165002326036) (lf 62129454227497) (lf 62129454227497)) (lf 3457357)) (node (node (lf 14698111123) (lf 9372062981116543303732) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575462789254) (lf 1022418281623388198) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194343) (lf 999883785980084250) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 92370185240710) (lf 9371927876426256826426) (lf 92370185240710) (lf 92370185240710)) (node (lf 51133264076869) (lf 1022439175968505948) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783975) (lf 8117450188125295378468) (lf 17114783975) (lf 17114783975)) (lf 139646903238710))) (node (node (node (lf 1106053) (lf 1144040758250029158) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 1117012562409193562) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 9529720846) (lf 8523604055) (lf 8523604055)) (lf 3359011)) (node (node (lf 10403094675) (lf 981883680853508148) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 1022401787874983958) (lf 68723570860077) (lf 68723570860077)) (node (lf 909421) (lf 6789095455934860443670) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 2214813711) (lf 17046683702) (lf 2214813711) (lf 2214813711)) (node (lf 14027399365) (lf 990888681689284656) (lf 14027399365) (lf 14027399365)) (node (lf 132506789224625) (lf 882795691481792544) (lf 132506789224625) (lf 132506789224625)) (lf 837764092583575559)) (node (node (lf 11342766245) (lf 16107044948) (lf 11342766245) (lf 11342766245)) (node (lf 52232641372183) (lf 675616912067182604) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 127554489745446) (lf 136904835801273) (lf 136904835801273)) (lf 14630838362))) (node (node (node (lf 1138699) (lf 98967589650476) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782356) (lf 1144050653250650212) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 827491) (lf 108861181181966) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 12147957909) (lf 131953475846196) (lf 12147957909) (lf 12147957909)) (node (lf 17114325179) (lf 124804904779802) (lf 17114325179) (lf 17114325179)) (node (lf 1941675) (lf 10066591766) (lf 1941675) (lf 1941675)) (lf 3539301)) (node (node (lf 6375530511) (lf 136347495727158) (lf 6375530511) (lf 6375530511)) (node (lf 5033730061) (lf 124807857881148) (lf 5033730061) (lf 5033730061)) (node (lf 2007267) (lf 972885277557686304) (lf 2007267) (lf 2007267)) (lf 1144008872412823596)) (node (node (lf 3959775243) (lf 16107044964) (lf 3959775243) (lf 3959775243)) (node (lf 9076798002144061571270) (lf 7010510422517748121612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065690716) (lf 118759604551736) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 119855693643860))))) (node (node (node (node (node (lf 548871) (lf 126452897726548) (lf 548871) (lf 548871)) (node (lf 837764100167843978) (lf 136354877866086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798001593970114710) (lf 96766418878476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 12751192124) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403029131) (lf 9371756731943835041836) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 9298276032309361573990) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859779) (lf 8560289127390813863950) (lf 1859779) (lf 1859779)) (lf 3359031)) (node (node (lf 84023517546404981246148614) (lf 981883680853753908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1556664) (lf 16845586458) (lf 1556664) (lf 1556664)) (node (lf 1859787) (lf 91269531746326) (lf 1859787) (lf 1859787)) (lf 3309929)) (node (node (lf 2617548835) (lf 1135039055815114806) (lf 2617548835) (lf 2617548835)) (node (lf 6241689613) (lf 1859644) (lf 6241689613) (lf 6241689613)) (node (lf 2023635) (lf 13959299104) (lf 2023635) (lf 2023635)) (lf 98964972666932))) (node (node (node (lf 1335443) (lf 1035945568885194759) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 131948912345172) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909905947) (lf 81373390077966) (lf 52232909905947) (lf 52232909905947)) (node (lf 9408965512754617893054) (lf 8560181070686570725444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 79174434898054) (lf 131952938975276) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524279136309) (lf 1022431474018287628) (lf 66524279136309) (lf 66524279136309)) (node (lf 135805189808295) (lf 990873288056242196) (lf 135805189808295) (lf 135805189808295)) (lf 3195197)) (node (node (lf 10268893333) (lf 1080962874132430900) (lf 10268893333) (lf 10268893333)) (node (lf 109964384813188) (lf 1022408385884373028) (lf 109964384813188) (lf 109964384813188)) (node (lf 16980517101) (lf 8117540252421261557782) (lf 16980517101) (lf 16980517101)) (lf 3539315)) (node (node (lf 99517413499043) (lf 102261292957754) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107586579) (lf 1022435876628267088) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 828752495416639524) (lf 8121147479) (lf 8121147479)) (lf 1089590))) (node (node (node (lf 581639) (lf 136348502524004) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 9371927891819419615318) (lf 7583703085) (lf 7583703085)) (node (lf 68725718605909) (lf 8191048001141289992206) (lf 68725718605909) (lf 68725718605909)) (lf 3178773)) (node (node (lf 14026940559) (lf 9150566939844758159404) (lf 14026940559) (lf 14026940559)) (node (lf 94905178115550791936065562) (lf 1022408384810631188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136905372803303) (lf 1044916484390223892) (lf 136905372803303) (lf 136905372803303)) (lf 3342673)) (node (node (lf 10403094669) (lf 981886979388424246) (lf 10403094669) (lf 10403094669)) (node (lf 7047028807) (lf 1022431475763118118) (lf 7047028807) (lf 7047028807)) (node (lf 62129856913489) (lf 96767358402586) (lf 62129856913489) (lf 62129856913489)) (lf 3359103)) (node (node (lf 1384489) (lf 8855473085556978401338) (lf 1384489) (lf 1384489)) (node (lf 12544200349672429731860) (lf 16846143582) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440295513) (lf 8560081975002093977638) (lf 66528440295513) (lf 66528440295513)) (lf 102263507681338))) (node (node (node (lf 1187973) (lf 1144046255808168048) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 9371981937213971415130) (lf 12148170899) (lf 12148170899)) (node (lf 139652943790294) (lf 8191183109130111352846) (lf 139652943790294) (lf 139652943790294)) (lf 3309861)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 1007727) (lf 8559982887014198624278) (lf 1007727) (lf 1007727)) (lf 3440987)) (node (node (lf 6375612439) (lf 139646433132598) (lf 6375612439) (lf 6375612439)) (node (lf 15638143177) (lf 124806918275128) (lf 15638143177) (lf 15638143177)) (node (lf 1085498367650955440) (lf 999900278654697504) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94566926286892)) (node (node (lf 12416524453) (lf 126458199326806) (lf 12416524453) (lf 12416524453)) (node (lf 119311441748167) (lf 855760899175350284) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121530463204868280) (lf 1044931877553012784) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 16107217008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 139654083887216) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526426865737) (lf 104463000387596) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 13153894460) (lf 2089087) (lf 2089087))) (node (node (lf 11476787339) (lf 1035922479140749356) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 9372063014101892137072) (lf 134702322458773) (lf 134702322458773)) (node (lf 13134568226422340206660) (lf 675621310113693716) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522871)) (node (node (lf 117657945956486) (lf 1135006070466052148) (lf 117657945956486) (lf 117657945956486)) (node (lf 1597507) (lf 124806381305888) (lf 1597507) (lf 1597507)) (node (lf 9224444023323630321834) (lf 855766396733718550) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539307)) (node (node (lf 11476967587) (lf 1144052852273938486) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 16845881406) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 14764703776) (lf 2056371) (lf 2056371)) (lf 98962757812231))) (node (node (node (lf 1089541) (lf 119855827943514) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 1080990361923141716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 104576584816600607743361050) (lf 7010438366023221690382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3416479) (lf 127556503011396) (lf 3416479) (lf 3416479))) (node (node (lf 1140973581) (lf 94564711563308) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 1130485979371716622) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 14563877013) (lf 8855473082258443518004) (lf 14563877013) (lf 14563877013)) (node (lf 12027664485213765386246) (lf 1022424878559035428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1957999) (lf 8560289131788860375062) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 810742502000967812) (lf 1144016568389894202) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698569923) (lf 16846028880) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 101166076067876) (lf 8523800631) (lf 8523800631)) (lf 8926298166))) (node (node (node (lf 1630343) (lf 139647037456484) (lf 1630343) (lf 1630343)) (node (lf 132503030833321) (lf 9150666042126304673878) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810651) (lf 78069352366094) (lf 1810651) (lf 1810651)) (lf 3293461)) (node (node (lf 936845489248256140) (lf 9371981911925203976236) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1126004372998078634) (lf 1130511268542185492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136905372803241) (lf 8560172037099036901396) (lf 136905372803241) (lf 136905372803241)) (lf 3490133)) (node (node (lf 10335977612) (lf 688182) (lf 10335977612) (lf 10335977612)) (node (lf 5973352521) (lf 1044959919260631078) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510795824) (lf 8191210137324945391642) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3473791)) (node (node (lf 7046766631) (lf 9298276008120105762874) (lf 7046766631) (lf 7046766631)) (node (lf 48934106587207) (lf 6124958620587021942796) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693419988264353848) (lf 882796790993616934) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 1080966174076698682))) (node (node (node (lf 1253521) (lf 1144050653720461432) (lf 1253521) (lf 1253521)) (node (lf 33538661834773) (lf 9372063002007264231514) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832836817) (lf 999877188910546958) (lf 14832836817) (lf 14832836817)) (lf 3375405)) (node (node (lf 1220629) (lf 837768493448773684) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 990874388038123542) (lf 516155) (lf 516155)) (node (lf 811051) (lf 82467398877206) (lf 811051) (lf 811051)) (lf 3318163)) (node (node (lf 1812127759) (lf 1135024762163740726) (lf 1812127759) (lf 1812127759)) (node (lf 6107521091) (lf 990893079735795768) (lf 6107521091) (lf 6107521091)) (node (lf 974899) (lf 122052099407904) (lf 974899) (lf 974899)) (lf 1080958477495304236)) (node (node (lf 15637881001) (lf 139652339056726) (lf 15637881001) (lf 15637881001)) (node (lf 119311441649815) (lf 6125057699778824273932) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 118759067680816) (lf 1007707) (lf 1007707)) (lf 16644104312)))) (node (node (node (node (lf 1597573) (lf 138547525812308) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 1080981565829988436) (lf 59927477723173) (lf 59927477723173)) (node (lf 14564384969) (lf 120955675049996) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544365527102) (lf 14764703804) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1155085) (lf 837764094328520748) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 124803965255692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65428391796839) (lf 8117243013746342936596) (lf 65428391796839) (lf 65428391796839)) (lf 3277113)) (node (node (lf 3825410071) (lf 9298122882434240004148) (lf 3825410071) (lf 3825410071)) (node (lf 14161600707) (lf 124807857881120) (lf 14161600707) (lf 14161600707)) (node (lf 925805) (lf 7305766419586253045782) (lf 925805) (lf 925805)) (lf 3441009)) (node (node (lf 1351717) (lf 12483067962) (lf 1351717) (lf 1351717)) (node (lf 16174948553) (lf 16845930564) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056518695862450) (lf 747687702123823140) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1080962875541815348))) (node (node (node (lf 565253) (lf 1144034161180262490) (lf 565253) (lf 565253)) (node (lf 3288653839) (lf 1135039055815114836) (lf 3288653839) (lf 3288653839)) (node (lf 122610245001371) (lf 8191029986742780477454) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 127557308317776) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 1135001672419541036) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 1130512367651176462) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642343) (lf 7231871355800711905300) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 50031738707987) (lf 9150666023434607001652) (lf 50031738707987) (lf 50031738707987)) (node (lf 963880284776317062) (lf 15235055652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735143) (lf 855768595756744730) (lf 8523735143) (lf 8523735143)) (lf 3219847)) (node (node (lf 56628540153895) (lf 981886980059775034) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972369477) (lf 14496325720) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 990882084149493796) (lf 17114800375) (lf 17114800375)) (lf 136348368306230))) (node (node (node (lf 598033) (lf 1135033558861054054) (lf 598033) (lf 598033)) (node (lf 16174686353) (lf 9372081014206750490710) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451415) (lf 990869989521358862) (lf 69825364451415) (lf 69825364451415)) (lf 3178785)) (node (node (lf 5570207763) (lf 9372080991117006307372) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1044959918052671508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117020816129196200) (lf 8117540251321749930004) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539287)) (node (node (lf 120956615032972) (lf 16107044918) (lf 120956615032972) (lf 120956615032972)) (node (lf 14027399367) (lf 124806381404208) (lf 14027399367) (lf 14027399367)) (node (lf 132507057856721) (lf 8560289133987883630618) (lf 132507057856721) (lf 132507057856721)) (lf 810742499852582956)) (node (node (lf 3825606697) (lf 14630469716) (lf 3825606697) (lf 3825606697)) (node (lf 48934106488855) (lf 6493920523659648335884) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 8117540261217354580006) (lf 136905641238745) (lf 136905641238745)) (lf 1144016568994218042))) (node (node (node (lf 1646745) (lf 1144052852877934716) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 1135039055815114852) (lf 31339638464533) (lf 31339638464533)) (node (lf 14899970256) (lf 104463134605326) (lf 14899970256) (lf 14899970256)) (lf 3359023)) (node (node (lf 83418980840614172431630340) (lf 12080283700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341879) (lf 10067140630) (lf 8523341879) (lf 8523341879)) (node (lf 1941731) (lf 990874387567869974) (lf 1941731) (lf 1941731)) (lf 3424613)) (node (node (lf 6375563279) (lf 1117012562409111606) (lf 6375563279) (lf 6375563279)) (node (lf 5436432453) (lf 16845832248) (lf 5436432453) (lf 5436432453)) (node (lf 13651140118577370775602) (lf 12751192096) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1144008871808172037)) (node (node (lf 3959791659) (lf 136354072559706) (lf 3959791659) (lf 3959791659)) (node (lf 122609976533143) (lf 7674584201973245181964) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 990893079265771576) (lf 2056411) (lf 2056411)) (lf 17046683655)))) (node (node (node (node (lf 1597575) (lf 139647037456468) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1117012562409111636) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711884953) (lf 666610812324053006) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443678942) (lf 108864402407486) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11611021453) (lf 9371783753541599313964) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855654) (lf 1022418279878557708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563297027211302) (lf 828743699054985236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 5972893717) (lf 9150566944242804670516) (lf 5972893717) (lf 5972893717)) (node (lf 5704851525) (lf 127558583386144) (lf 5704851525) (lf 5704851525)) (node (lf 7315693613) (lf 8560145016600784257046) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839167571) (lf 1022439174492110918) (lf 5839167571) (lf 5839167571)) (node (lf 138555110105268) (lf 91270471270436) (lf 138555110105268) (lf 138555110105268)) (lf 1144013270325116980))) (node (node (node (lf 1613957) (lf 131948912345095) (lf 1613957) (lf 1613957)) (node (lf 11142328850567661928462) (lf 1144052852273938516) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 9224362949183415074970) (lf 6789095451536813932558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 127558247841886) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 8855401020266358947884) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 16845488142) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 882786895388966932) (lf 66527500738633) (lf 66527500738633)) (lf 3490125)) (node (node (lf 12550627467) (lf 9372080995515052818484) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 124805710315558) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 1044919782924877850) (lf 17114734831) (lf 17114734831)) (lf 3441021)) (node (node (lf 1035920284480454790) (lf 1080966172667314234) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51133264076821) (lf 1044959922884509788) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783959) (lf 107763145932836) (lf 17114783959) (lf 17114783959)) (lf 139646432886791))) (node (node (node (lf 1187975) (lf 1135039056419192944) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1135026961187111002) (lf 3959857203) (lf 3959857203)) (node (lf 14967070935) (lf 6125057700878335901710) (lf 14967070935) (lf 14967070935)) (lf 3457315)) (node (node (lf 12013707411) (lf 1035926877187260468) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 124804636344342) (lf 68723570810925) (lf 68723570810925)) (node (lf 893027) (lf 7010456384819777716246) (lf 893027) (lf 893027)) (lf 3293529)) (node (node (lf 4228128795) (lf 117653516222518) (lf 4228128795) (lf 4228128795)) (node (lf 14564270277) (lf 1130525564072607792) (lf 14564270277) (lf 14564270277)) (node (lf 1085498367919587536) (lf 11006148640) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 11543830572)) (node (node (lf 11879653543) (lf 16643981396) (lf 11879653543) (lf 11879653543)) (node (lf 103367511432038939215151126) (lf 6124994649384040972300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933528) (lf 828759092486406192) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1089636))) (node (node (node (lf 1006739467) (lf 810742496564248620) (lf 1006739467) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 1144052852273938532) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 843875) (lf 114358739402766) (lf 843875) (lf 843875)) (lf 3211569)) (node (node (lf 810731505810817156) (lf 136351522422836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17047216314) (lf 1022408385213284378) (lf 17047216314) (lf 17047216314)) (node (lf 1958115) (lf 6125057705276382412822) (lf 1958115) (lf 1958115)) (lf 3359079)) (node (node (lf 6375858199) (lf 138546787418166) (lf 6375858199) (lf 6375858199)) (node (lf 6241738765) (lf 124808529051708) (lf 6241738765) (lf 6241738765)) (node (lf 2007251) (lf 990899676335603744) (lf 2007251) (lf 2007251)) (lf 98964972421172)) (node (node (lf 11611234467) (lf 16643981412) (lf 11611234467) (lf 11611234467)) (node (lf 8191327264458147414166) (lf 7231871351402665394188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 120958627840056) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 119855827861588))))) (node (node (node (node (node (lf 155659) (lf 131950321729620) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 7231952416195958210572) (lf 1777753) (lf 1777753)) (node (lf 139105000128748) (lf 972885277557686332) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 11476770955) (lf 11543167020) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 9372063008604333998182) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859747) (lf 122055320911886) (lf 1859747) (lf 1859747)) (lf 3408183)) (node (node (lf 83573018345606) (lf 98962758074420) (lf 83573018345606) (lf 83573018345606)) (node (lf 1556656) (lf 124805575901216) (lf 1556656) (lf 1556656)) (node (lf 1859755) (lf 96767089967126) (lf 1859755) (lf 1859755)) (lf 3359083)) (node (node (lf 2885984291) (lf 1144046255204073526) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285802479684) (lf 2056252) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2023603) (lf 990910671452045344) (lf 2023603) (lf 2023603)) (lf 98961684070407))) (node (node (node (lf 1597587) (lf 1035945571099918422) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 136347495727188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 104576584825608357357961290) (lf 675618011578810382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 114362363281476) (lf 3162371) (lf 3162371))) (node (node (lf 9664848006) (lf 136350985551916) (lf 9664848006) (lf 9664848006)) (node (lf 66524279136297) (lf 15234859020) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076870068535266394310) (lf 999880487445200916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244349)) (node (node (lf 12416393367) (lf 1116991671688265780) (lf 12416393367) (lf 12416393367)) (node (lf 13222035588) (lf 1022413883442593828) (lf 13222035588) (lf 13222035588)) (node (lf 16175177901) (lf 118757322850326) (lf 16175177901) (lf 16175177901)) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 1080966172667183162) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7231952429390097743908) (lf 8121147447) (lf 8121147447)) (lf 1105974))) (node (node (node (lf 1171591) (lf 138547391594596) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 1144031961552814166) (lf 7583703057) (lf 7583703057)) (node (lf 8389369947) (lf 84671925010446) (lf 8389369947) (lf 8389369947)) (lf 3195157)) (node (node (lf 11879456909) (lf 9371927868729675431980) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 1022413882368851988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 132506789404873) (lf 9932603412) (lf 132506789404873) (lf 132506789404873)) (lf 3375445)) (node (node (lf 14832328853) (lf 1116994970222805046) (lf 14832328853) (lf 14832328853)) (node (lf 5436416069) (lf 1022435873809694758) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 101165404979226) (lf 62129454063665) (lf 62129454063665)) (lf 3383707)) (node (node (lf 2751782949) (lf 9150666026733141884986) (lf 2751782949) (lf 2751782949)) (node (lf 12544200348022960848916) (lf 15571116136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66527500640313) (lf 8560118003799113007142) (lf 66527500640313) (lf 66527500640313)) (lf 102263641899066))) (node (node (node (lf 1253509) (lf 1135043453861691397) (lf 1253509) (lf 1253509)) (node (lf 12550824099) (lf 9298239996915272777818) (lf 12550824099) (lf 12550824099)) (node (lf 14967087321) (lf 101164599672846) (lf 14967087321) (lf 14967087321)) (lf 3326245)) (node (node (lf 12013756563) (lf 837768492375031860) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 82470016352278) (lf 4228341815) (lf 4228341815)) (node (lf 909387) (lf 84672461881366) (lf 909387) (lf 909387)) (lf 3473755)) (node (node (lf 4228128783) (lf 981902372551442486) (lf 4228128783) (lf 4228128783)) (node (lf 8560262142083443769540) (lf 1022424879901212728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1085497268139327664) (lf 12348489760) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94567060504620)) (node (node (lf 15637749925) (lf 131955757547606) (lf 15637749925) (lf 15637749925)) (node (lf 135804653084887) (lf 936825693675978764) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056315) (lf 11811651632) (lf 2056315) (lf 2056315)) (lf 16107233392)))) (node (node (node (node (lf 1138821) (lf 138546787287045) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 138555109113976) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691760790363645214744) (lf 107761535320076) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529118) (lf 13288128572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 13624270987) (lf 1116987273641377836) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 9372081028500401651824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13134568226422340206628) (lf 6124994653782087483412) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3178809)) (node (node (lf 117657878806662) (lf 1144013269855010868) (lf 117657878806662) (lf 117657878806662)) (node (lf 97322144410151951708749891) (lf 124806918242336) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1941613) (lf 990874387568099350) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 12013838499) (lf 12482936890) (lf 12013838499) (lf 12013838499)) (node (lf 7583965257) (lf 1022431477776384068) (lf 7583965257) (lf 7583965257)) (node (lf 1859795) (lf 1044957166320730144) (lf 1859795) (lf 1859795)) (lf 98965107015732))) (node (node (node (lf 106501) (lf 1035947770123173978) (lf 106501) (lf 106501)) (node (lf 1062944631225090188) (lf 1117019159478976596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104576584825607806998102042) (lf 7231799294908138962958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 118760544075846) (lf 3514795) (lf 3514795))) (node (node (lf 2214731791) (lf 1035922479140995116) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 1022401787338113038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841)) (lf 3359043)) (node (node (lf 14564139161) (lf 9150620987438333214772) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 1130511269615927332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 122055857782806) (lf 7584211047) (lf 7584211047)) (lf 3449251)) (node (node (lf 810742502202318980) (lf 8855401027962940342330) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14698569875) (lf 999917871176597592) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 855774093315112996) (lf 7986798679) (lf 7986798679)) (lf 126452763508790))) (node (node (node (lf 204807) (lf 1080990363466727526) (lf 204807) (lf 204807)) (node (lf 11879686289) (lf 9298239994716249522262) (lf 11879686289) (lf 11879686289)) (node (lf 16980353243) (lf 855761998686978062) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 1204243) (lf 9372026947921477763116) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1022425976996937748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117024664621465800) (lf 107762072190996) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359063)) (node (node (lf 120956615032972) (lf 14362001462) (lf 120956615032972) (lf 120956615032972)) (node (lf 7047094345) (lf 15235072038) (lf 7047094345) (lf 7047094345)) (node (lf 132507192074449) (lf 104463939911706) (lf 132507192074449) (lf 132507192074449)) (lf 3506559)) (node (node (lf 3288670245) (lf 9372062984415078187066) (lf 3288670245) (lf 3288670245)) (node (lf 52232775721031) (lf 7010402336126691033100) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 11140562982) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1116994971095728186))) (node (node (node (lf 1384593) (lf 1144050653854679160) (lf 1384593) (lf 1384593)) (node (lf 29140480991253) (lf 9372081016405773746266) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060556402896) (lf 9529950222) (lf 122060556402896) (lf 122060556402896)) (lf 3440941)) (node (node (lf 46732801122323) (lf 8855274923874838855732) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523341883) (lf 1022438071759241238) (lf 8523341883) (lf 8523341883)) (node (lf 614443) (lf 855766396733489174) (lf 614443) (lf 614443)) (lf 3514795)) (node (node (lf 4228079639) (lf 1144031961552699446) (lf 4228079639) (lf 4228079639)) (node (lf 14698504387) (lf 1044959920468590648) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 491552) (lf 811091) (lf 811091)) (lf 1116987274514333740)) (node (node (lf 1400875) (lf 14630551642) (lf 1400875) (lf 1400875)) (node (lf 135804250415255) (lf 6789140486433576091660) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 120958090969136) (lf 1007675) (lf 1007675)) (lf 16912523388)))) (node (node (node (node (lf 1138823) (lf 139646433132549) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 1135024762163740756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711885015) (lf 127552744914956) (lf 16711885015) (lf 16711885015)) (node (lf 115457101795695841518534718) (lf 14898937916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3020038157) (lf 8043618180232095678508) (lf 3020038157) (lf 3020038157)) (node (lf 1098977826827436180) (lf 1022407284762116108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65427989127239) (lf 82473304375316) (lf 65427989127239) (lf 65427989127239)) (lf 3309881)) (node (node (lf 5972893719) (lf 9371909858729212428340) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 124808529051680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194605) (lf 7674701301061115166742) (lf 7584194605) (lf 7584194605)) (lf 3457393)) (node (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (node (lf 16174948497) (lf 1022431477910601798) (lf 16174948497) (lf 16174948497)) (node (lf 16980582645) (lf 7010510435711887654948) (lf 16980582645) (lf 16980582645)) (lf 1116991672560844852))) (node (node (node (lf 1155205) (lf 126452763508836) (lf 1155205) (lf 1155205)) (node (lf 7449600039) (lf 1144046255204073556) (lf 7449600039) (lf 7449600039)) (node (lf 9224371956933029675210) (lf 8559964868217642598414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 127557845188696) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 1144008871808499756) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 1130525561790906382) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642341) (lf 96766955749396) (lf 66528037642341) (lf 66528037642341)) (lf 3375437)) (node (node (lf 50031738707979) (lf 9298239976024551850036) (lf 50031738707979) (lf 50031738707979)) (node (lf 1035937878814244998) (lf 16845668388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909415) (lf 882790193923620890) (lf 909415) (lf 909415)) (lf 3375485)) (node (node (lf 6912663591) (lf 8855419042361449857082) (lf 6912663591) (lf 6912663591)) (node (lf 48933972369429) (lf 15235481688) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 11006345252) (lf 16712130791) (lf 16712130791)) (lf 138547391594550))) (node (node (node (lf 598041) (lf 1135033558995271782) (lf 598041) (lf 598041)) (node (lf 1080961228892078224) (lf 1035947767908565082) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6376087639) (lf 999877188910317582) (lf 6376087639) (lf 6376087639)) (lf 3211553)) (node (node (lf 3422773267) (lf 12080037940) (lf 3422773267) (lf 3422773267)) (node (lf 33539064504365) (lf 15234924564) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579047833768) (lf 122055723565076) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211609)) (node (node (lf 14765162636) (lf 16643981366) (lf 14765162636) (lf 14765162636)) (node (lf 14564270279) (lf 1130512369932877872) (lf 14564270279) (lf 14564270279)) (node (lf 132507057856689) (lf 122056126218266) (lf 132507057856689) (lf 132507057856689)) (lf 94566925910060)) (node (node (lf 7046832169) (lf 819284) (lf 7046832169) (lf 7046832169)) (node (lf 47834326425623) (lf 7231790286609372577804) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 118758396592166) (lf 136905641238713) (lf 136905641238713)) (lf 1106004))) (node (node (node (lf 1646761) (lf 810742494550982700) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 1144046255204073572) (lf 33538661720085) (lf 33538661720085)) (node (lf 14899937488) (lf 107761669537806) (lf 14899937488) (lf 14899937488)) (lf 3408175)) (node (node (lf 10182981059645284720644) (lf 117659824472116) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341879) (lf 15234940950) (lf 8523341879) (lf 8523341879)) (node (lf 2056429) (lf 999881586956828694) (lf 2056429) (lf 2056429)) (lf 3457381)) (node (node (lf 6375858203) (lf 1135026961187029046) (lf 6375858203) (lf 6375858203)) (node (lf 6241787979) (lf 124807320944700) (lf 6241787979) (lf 6241787979)) (node (lf 2023669) (lf 891820483057057824) (lf 2023669) (lf 2023669)) (lf 1144008872278605868)) (node (node (lf 483371) (lf 138553095848026) (lf 483371) (lf 483371)) (node (lf 135804653068439) (lf 90169349013516) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 12348522552) (lf 2056379) (lf 2056379)) (lf 17046757502)))) (node (node (node (node (lf 1204363) (lf 117654455762951) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1135026961187029076) (lf 97318390292621) (lf 97318390292621)) (node (lf 1117012018962432152) (lf 6124985643284297842702) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148555360443678910) (lf 114361960628286) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 774698310208405636) (lf 11543412780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 124803965485068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131407277777095) (lf 882786895388737556) (lf 131407277777095) (lf 131407277777095)) (lf 3473723)) (node (node (lf 3825475609) (lf 9298140896832749518900) (lf 3825475609) (lf 3825475609)) (node (lf 6778593349) (lf 811040) (lf 6778593349) (lf 6778593349)) (node (lf 1024109) (lf 104463671476246) (lf 1024109) (lf 1024109)) (lf 3424627)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107603027) (lf 1044959921408114758) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543)) (lf 1144013270459334708))) (node (node (node (lf 122887) (lf 131950455947364) (lf 122887) (lf 122887)) (node (lf 11142328850567259275278) (lf 981902373222563926) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 9224371956382669815962) (lf 7010456380421731205134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 5436219409) (lf 9371909854331165917228) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665770) (lf 1022399588717477908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500738601) (lf 936830091722719252) (lf 66527500738601) (lf 66527500738601)) (lf 3178833)) (node (node (lf 14698111115) (lf 12482723894) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 1022421580158320678) (lf 4899528773) (lf 4899528773)) (node (lf 17114718439) (lf 10335027226) (lf 17114718439) (lf 17114718439)) (lf 3473789)) (node (node (lf 1035920284480454790) (lf 1116994970223149114) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933972254741) (lf 14764761180) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 8117540260117842952228) (lf 16577781975) (lf 16577781975)) (lf 139647037456438))) (node (node (node (lf 1253511) (lf 1135039056553410672) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 1144034160576069722) (lf 3959873587) (lf 3959873587)) (node (lf 17114587355) (lf 90169483231246) (lf 17114587355) (lf 17114587355)) (lf 3195173)) (node (node (lf 14161191059) (lf 1080962874132054068) (lf 14161191059) (lf 14161191059)) (node (lf 1423171021246464044) (lf 1022407285433204758) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 893003) (lf 7231817313704694988822) (lf 893003) (lf 893003)) (lf 3342681)) (node (node (lf 6375612443) (lf 131948912214070) (lf 6375612443) (lf 6375612443)) (node (lf 15638012101) (lf 1044959919931719728) (lf 15638012101) (lf 15638012101)) (node (lf 1085498367919587504) (lf 999890383049900064) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 94566926155820)) (node (node (lf 12416524455) (lf 16912449620) (lf 12416524455) (lf 12416524455)) (node (lf 103367511405016791359471638) (lf 7010438364923710062604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521933496) (lf 7231952435987167510576) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1106020))) (node (node (node (lf 1812045835) (lf 8043591158634331406380) (lf 1812045835) (lf 1812045835)) (node (lf 11363464594523139899412) (lf 9150666050922397696102) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 811075) (lf 118756785979406) (lf 811075) (lf 811075)) (lf 3375413)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (node (lf 12819308721) (lf 1022421579353014298) (lf 12819308721) (lf 12819308721)) (node (lf 2056431) (lf 738672806287671318) (lf 2056431) (lf 2056431)) (lf 3408231)) (node (node (lf 6375858191) (lf 139646433263670) (lf 6375858191) (lf 6375858191)) (node (lf 6241787973) (lf 124809065988156) (lf 6241787973) (lf 6241787973)) (node (lf 2007219) (lf 13153894432) (lf 2007219) (lf 2007219)) (lf 837768495663366196)) (node (node (lf 12550774955) (lf 16912449636) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061571222) (lf 91268860657676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050138345532) (lf 122058139484216) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 8926298196))))))
set_option maxRecDepth 524288 in
private def p25201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f2620e8b87872e01e2470c25d04be238259bc72f0d111c7e397871f0ae91e3e3c78a1291933c3434f48998e6a18f23c7c9f708aa27aa2c4c767110216242c084ff0af2157c2ae85df1e5e07a4065878f119201e474d804d0952226442b478f8f1e232601d803d17922cdc2458b948f630b6c16c87548f1f032c2bc85810bbe07a479785f30b1213fc2fb80791d36006c02684a9056a094417f878f11321f2c42d87930f621dac0cd82d905d636ba44ccbc916a212645d1478f83d20ad412881a68ecf220427f87670f1e07a4266855e9103160427f8579099615743e3c3610bb91e3e3b38f310f8e23242fb8b8704aa1e3a3e3c7671e62142427f85f70ac627fc5c3878f019208b415a87c7113223b23e3c2d911011e3e15a878f1d021f1416c878a8f1f1f1c16c878e8ecf3cc42c085790bbe133426587669193211c4248f1a8ecf2e1c794876705ae0b6449488c89e5317dc794830a8ecf1634284857911020a4c01c876710923cca3b3c2db007224a43b38f339e360c2a494c251061522063c789290f160b6c03c8f1b110202741164f318b1a16042fb8579170e0ae42f08b75025a0a4c56c8273125223b418582db04a22202797c5810af2177409785de91330b7444c4f2d960a056457c4f2b8d8e0f12794c7c70f8a3c6a793c65f0c693c9634d86868c7318e4079870f0c953a9e02c8ea70db51b0631b87270d81198639386609e47212c42680789e43031403c4f1f825e01e278ec41707fd3c6e12a825300f10b0e0fa82db05853bc67788e4a9e3317b412f81331cd210a4351c6a30d5a1baa78bc5f30b7614fc30f4f158bde0bac7794e6f8b6639ba166c2cd0c3d1b4e39786d29e27032c03c4f118d5a1a8a787c68b1e1b1c643814ebd8bde0bac75e4f0b8bde097c784c2e9057d18463a286990bd618442b682be9e0f39dc39b4f058282394a770c5a90a6a183a282c5050b1e10f2737c1030541390e06180a48c0f14943034e3f86be01e2169c5f71c7e0b4c721826704d23b82304c5f70c12182c2bf8e6e9e073a9c02c4e3f8bee142c10082031c7d3c0632c86938e4e1a4a34bc6ed0d2d3bfe1d083dc9dfb128426a42cd8b0e0b3277dc5310c1d1c2e38584f09dbf14f430e4edd889618242be84369da716f430e4e418bee164c13382691dbe10fa16ac5f7089a050421d84390a16164c16a47398bee10ec21c850b1c8118b631687388dc717b428f8ed28c6318c439b85fc8dc317b437186e11db93bb677686d28dc31b8431887370bf53be63a386e09dbb17b4215842909ce3b7277bc5391cfd18562f586149deb14f43114ef38b5a184a371c5e90e8a1d24318862d0e6e1b8c2158ef189be17ea201c0e1021d0b462fb82d087fb100c2c283fc9ddf14e42f585ad05ea1842776c72f0e953bae2f585a90a6a1842774c47d0939180e28f8602837b120c24381bc8e0f18c438384f08e1313c411c87090e7619da773c6010dd313c439b87470e0d18be31786e89dcb17dc1694ee38e761b8a770c3711dbf0dbc0154e738c1e39cc3714edd8ad6183a76dc485090e00aa35dc7190d753b662a58ed78e721cec38947119c8a1c4233ac5171d8e152c33a87470e213b561cf8443084d3b4e3a286310e6e111c2fd4ed18a623b3e2f586109d9b3ac43a24ecb8cf21c0639787009d9307dc11c4ec783e2091411c4ec58a0613cc1144ec38a0613fc1664e4d9c9a13c2760c6171d5a08e275fc4f10dce1c643854ebd84be0afa75dc1f704be0b1a75cc129020d183e2f5860e9d6f11f425885110642123275ac42707121b843a386b69d671b84758c7470e6d3abe38c867a9d5b19ec38c874c821302a4053801f00da0422755c0d901f93aa602581ba855b0ab402c86951d4f1c3c31c42998076076c0c581aa851f0a3c2bf82989d4b012c0ee81ba81bf0e9c21c40dd81be03742ca4ea384c20b321f3c35507310f8e1f183e70b293a8601c812b00f13a5625083591d293a7e24184a30a193a760c581a89b03013474e4d7983ba076c1144d779aee0d0419f8d789aef36041a38d769d3b0c4c19a4e9580963a5274dc04b03be01e2000c009000207440ce4e99886a143274bc7350cf93a560df802906713a4e026835900f13a466c985471b093a3e17f8d629d1b120c2f985bb0b29197e39a865e9d17076c025818b037d3a2602581dd03811ace39986b29d0f17a421586e10c621cdc3004e858bd21a6435086310c5e1cdc374842b09be1802741c5f108a2165c3044e81856e0ae403c4e7f8bd616b417b86169cfb0d8c03c4e7b9cf6180439b86310d321c6c15f84ed0ae939ee26e84e10aea0afc73cc71f0e5e1a7273bc7470d3139d62f5825f0b5a0b1c72f86109ce718b43a444d189a210fa729c5f71ca539c6294822c9cb311ec28e8e589cdf13ec1664e6d84c20a5a735c2b5052539a609982c69ccf165c732c5f10c11398e29082dd0bf939862f5861509b617f272fc7490d371cec34d4e5d84ba0afa72dc5f10c0d39660cd84909caf17dc1664e558bd61b8437186310c5a1cdc3a485fb09b6183a729c1ff05a139462f586130e9218b4371836b0a46393c2b784269c9f17ac29c81f10c2213c43a48e4d8e761c22725c5ed073e11142134e4986220d4c1924e478bda04cc1614e458e8e1d12721c43d1c83164c1694e3f887a13461d683af0055133e267807709a1) (q (ReplayFast.packedGroup 6 0x1b02051c15b18c5023e051808d011e1432425c05901e2191c31a48239a8635840ad8c60900732240ad8d588f93141c10182010b2a1e461d483ab0055104e08e803508251d4e0ab8151010a027a3a2c0c5011e0292381c51d0336085a34cc5ed0bd629ba344c04d07f9179629b85a90c2d178e2f185770bc919fe23c867b88362ab2318c061003606aa308cc5119e205b469b46019a7233d40b68c548b1317a4318449d9c8a1bc2016c03900762d0c016423f8eae0b9c3ac423388fa14dc2d8867e80b71da43ab875908fa14dc2d881b703ee2cba016c4ff0fde08cc2c4802d1d62016c3c5877f0f3a14640ddc1f7047d016e27f802d1d621fbc119858900b614840dd87c5109607c411fc2ef0c2106ee27f87ef04661624016805b09fe3ac40dd82ed05f21f4a0ddc03b033636e202dc233047e0bb433d402d8f021f7427f87ef04661624016849d033611ec009852100b601a40dd82e50bd207c43448e5d0d321d1c378866d0e6e124410d83850c011a260cd853500762d5c3e4467f836e126a33dc03700762e543ac4589806e00ec5ca87b10efe0b743ac402d84661624016877c8c2314e4121c5e90c2100b629082e50bd200b42e187a10f5a1d4c0fb825d1cba11ec0cd86990e8e1bc4336867f091e124410b827904fe075c1a5824302360ab22fec4490f85162601b803b093a2e543aa449d85ca08fe119803700762e542f487590eca397428c863084673a5c02d8069002606ec29a803b006e3b9c11f8eb1046612742c482dd0f3a1e4417a81b71b2e084c5fd4589807200ec3bb87550ed20bd40db8d9704ee32ca24ec05b00d2004c0dd8037007600f42fe867b0b5a12743c587910a7207c417a847b036e37446cb8bfb0916083c24d8ecb0471127602d8069002606ec24e8589106d12760cd82f5093919ee01d879d10963c2442c45fd8eee1da42c4c2f5036e372a119c03b006e3b9c3d6877d0eae14640cd81f105ba162410b805b00d2004c0dd803b093a08cc6ce45898bd219cc35687431cc5127601d8db8847f016c034801300ce06ec29a803b006e3b9c2f480650022003c17282fb0146041c79387a50b5a08fc24e82dd0f2214e40f881b70b1233f462e8bed02f60844760458983e214e410682131d822f740bd8bcc893b003c032805b014600e401d87550ed206dc6ce8277183e323c0b08c9a847f01a4009805b007600dc77381bb0a6a0bec79382e50bd212743c58765106e07c412d81b71cc614e42d6873f0e7a1cdc38c872f0e8e19ec3448745047e3ca4150449d80d2004c02d8067007600dc77381bb0a6a0bec79385ad0022041c17285e90a3212742c487910a7206dc6ca87030e321cfc2fe470383e211ec01b803d0cf61c0c11c849b041e122c5fe45898b5a0b9401d825b033636540db85390b1216e467f88228b13146423d85e90b123ccc3a3871b0e8a15d430b839b08a6116c78e458988f617a42be88030b121d1c38d87450aea185c1ce84531e3b3c744114cff820633fa799c47b0de219fc2478279095e0a8c2ef45898a3211ec2f486f10cfe1cdc248827f0782180224ec5190b5a0b9429a85e900761d543b48539036e36542fe825b08f61cfc39e87190e5e1c0c344849d09360a7419584af091609d42c44f318a323cbe2f485fc9e5305ec30b4f2780b601a400981bb00761e7442587bb0eee216416e8f09833606dc6ca4535890614d2773c25103fe08aa758c5b50b193a6e6d28cff05363652341c6830ce31c643384e97807200ec2cc8e6c9cbb07dc72e4535898a16dc29a4e79848208e26d7c19b1b6d18462fe8eb10c21333622a860e999700e401b8011001e055c0a68431028518c6318869888270efc20943e587ca165265ac5ef03ee3c225cac2510461179e01b803b0bcd2dd601c803b16852d8e01c803b1cd92d7613c86f78dee1c643414b57836e36725a5c6f50e5e19ba5a1c2b5051d2cbe24d88c9057d2be6281856295cb3abc34f4acd9cf215d2440c48b178d1d9e0e38b4c8bcf07fc117458d8a7a187a2c4c039007a32d46658499199914d629d84a88a1316e420b85dc89ff13fc01b803b0b121d9c28488810ab608ac26287ef0a3612bc23d85f50be6179c2fb858d0a692a8e38c86f6910313fc01b803d110114d63e1875f1032200c3fd82db03ea14d41b584471dcd163628c8039006e00ec01e847b0bce16342bc8321089212345518acd165e1bd4397873d0c02084c13b82970ea922065d68b9507022aa231bc7270c6e0162360c3930d8201623e5c0591e4e06722c5c6f50e5e1cf22c0c12700f113fe2c487cb0b1613fc2b188810b0215e412a8f1b1d0210742f046518e661942556c41d00f1162e55685db0b162b9238ec73b0e3a15d22c5c58b009201342c084010fb22ee41ea8ba295cb012457c4aad80921e9c57c8aad05362dd2556c04b16a11f2e2c48881072e2ab23c9c7cb05b21e4a556c5810af22ab42f0855b16c63a0231cc63900b1104e20980f30dae191e39a86468c7b18f474b824895c7221416c889c88270d242094ab780b2026444c86348db31b643938ab58cb20602556c3970ab6133420e846b082e2f247498049008e2b8c55a8ae5046a2ab255ac04716862ad46d78ab696872b8c5a18daf046a2d725a1c23516ad2b8e025804915c62d0c5a58daf87b61f625b1c04700962d4455e823516c5) (ReplayFast.packedGroup 6 0x3c744e389a7135e040c2048efe949b16cc2d38a4c9f6329247d7cf1d13313eb628f8eb49f57166415a85e09f53140c5fd4a498b6216cc5244fa7824a041a7d2c2611dc93e8e375862f1e221d3c38d84e91cfd3c9e1cf85ad04b63e8421384e709d63c9c73f4fa18b5a1b94317871f0e9e138c73f4f0f9e1e0a727cfc2dd0bfd3e7623e85b10e3d1f262fb85b90b320ad413087c90526051c7724f9b84c20b3a7ccc4af09513e5e0f887069f2b07d416d8f0a9e3b04cc12f8f1c9f27043c20180e3059d3e4631d87369f1f06c47374f8d836e374a7c5c25b11dd3e260818efe9e3b1c9421484ed1e3939ae2cc8e6a9f0f142c1164f8587420e7c50a4f83820616cc77f4f81825204327bfc3a11efb07dc3924f7b83be07027bcc4f309f60b327bbc5770afe3b0c30f4f7584c20a4a7b9c6470c653dc617d8f629cd339a411f4f6f873a0f0a7b6c1ff1cad3dae317874f0c2539562d08e549ed31d2431685fa9ecf14642fd4f65811a02a27b1c1ff17f53d8617c86128ca30e7c3284f5f889a11ca7adc5bb0a7e187272ace55084e137c27385fb1d9a183a328c4450ca2395421387491eb53d7615a85de9ddb3bb41ee4f5b89ce183a7acc4af0bb93d5e0ff81411dc93d567668f2e85a705041694f538d9a1d027a8c14108793d3612e82d91e993d3e18883349e9b3cbc78382c09e970c841e183871e931aec3654f47874210246e84f458a7e16ec1ab8365094d132620d84c90bb93d0e0ac8d1e9e8305240664f3f83c23aa279ecee3084d3cee228846e9e730d5c1ac85dc9e6f1d243168f35889239d2794cd891b060f5467d4f278e3a1d2278ec62f0cb937461908dd09e3318b43954ef581c23bce09381069de307b42694ee783fe3b9276fc1ed09ad3b7637686e49d733ae43684e4b9dc6392a76ac6d30dc93b4e04580a89d8f364c6c485c71acd3b062598cff8a3633fa6e8c4431ba208fa75dc7491d733b8c11f4eb59d6617fa391c5210bfd1946771862d0e4518ae08286510c553ac62208e74991f022c6474eab81160292751c5b50c393a7612e82c69d2f123474ac3c31cf71b3437c4e758a3e17ea734ceb30bf5398e06280a69cbb0e842238e4986d6109a723cc5b02c630e2721c1e3035d38be0f584d29baf093c12580789ba30f0c36486e49b97009c0834d9781c2041a69cc36b08550eae1fe83fb0756041a69bc45d074e10da67fc321091933f628c85fe979307dc1634b9583d6135a5abc0c3014d2ab66eb84991c5d1d1e18883388de710242e4423f86d61bca02dc23f00b51cee0228aac8e6b17ac76047338bda3ad2397c5e91cf51cb60fa8b56811f011c0474727872a2f22392c2e91e311c8e2f48ef08ceb091433a44d18bea1342390c5f51db90b362f982cc8e3717bc734471985d639d22f2c5eb0bc91c5e2f78e5c8e1f149c5ca42c38bde0b0a386c5331d8d042602481088e170b9c75d46fd8bd63bca379c5ed1da9123623d848c81e300c4078419f8066067a0d0c03303410676019819c864700d41914099805e0262082c041020903d601880f48373010c0dc40f7806203da0d1c033034503ce01880f2865f0114197432d808a0cb2198c0450661184e2f58612893711f424d46ef8e761bca31dc7470c750c3e3a3830e8c6b1d1c31a46cf8e8e1bf2361c7470d9d1a163a38684801b1c3c00646b18e1e1ac2331c70f0cc5190638786408d6b1c3c36146298e4e18a2329c7270ca5192639386488d5b1c9c35a468d8d5a1a32339c6ad0ce51b3637786cc8d7b1bbc35e47058e321c2a0c4c71903111bd638c87168ddb1cbc39646818e5e1a02364c72f0d911b7e39786f48d571aac36f46c58d561b12357c6ed0e0919ae376866a8ccb1bb433246a58e6a1a92313c7330c4d19a639986688aeb1c942ba465d8e4615d232dc7210ae918ee38d857489e31c34278430f8d5e0c3a0c4c65d031118d632d818880b318ec02c46338c6a0162315c63300b10036315800c8c5318a40064cf18642146c1c58095045e065424842bf8bde0afa163c5ef058d0b062f782c0858b17bc16245fb8bd217ea2ffc5e90bfd185e2f58616885717b4215442f8bda10ba213c5ed084d10a62f68428885b17b4216448f88f6123a248c47b092132ce0248eb8993717cc758458d8be61632647c0471c8513fe2f884fe98bb17cc77a46078be2181a628c5f31dbd307e2f98ed283b7076c7544bfd80723aaa201c0490805037e2fa80de97f717dc7514bf783b63a725f6c1e11d2906fe02581be8387012c0e14339809a0ce219bc04d066d0cd602683348677013419d46218be6188230fc5f30c3d188e2f986228c3b17cc30e46258be618920e0c04b038106a601d81a8887717d421d44398bea10e221fc5f5087d10de2fa8436887b17d421e4193890e064a18bc485062d02a602380a8895b120c256410b8092042a087c049021d0436024810c814f011c05340a5808e029204fc037013d03f601c80fc820f012408344ab890612aa254c4830951129e24184a6834f00ec0d341af807606ba0d5c03b035506b601d81ac864f00f41934325807a0c92194c03d06510b3e2fb82ce97bb17a4731460b8be2182a302c5f10c091d1602387448d3317a434c4631807618c2282c5f50a0906f602581bc979b00f47244b5785b604cc7428e46965f08441068bf68c4f189c0064aad8682))) (q (ReplayFast.packedGroup 6 0xc8c0228c7b07e60fb463f8353008631845fe828d0516166462f8c6707f231dc2518c8903c23bf2251c5c70916210a1fcc31106490c8e0228c7b07e60fb41fa835508ed0016002804f00a6103c19186b10db50fce1f9807502190fce1f98c7f008a31ec0218c6117da32241fc810b024a049c6128c670bc6171c40583bf1e9e31da1fcc353008a31ec013802501b20ce461283f909460c9463b83bf101620042e3848b18ce0a2462f44a3808631848008c670b8e202c1df84a1864a31da1fcc04518f6010c63084a30aee16645e6905b18ee317c1df848b10010fce0228c7b008631845f68c8906a604a41ab810b083e03642cc8bcd0bb2309463b8c670532317c13a848b0f190d4e0218c61008a31ec55e8abb06a604a41f683570216009c80284a506710d4e0218c61008a31ec55e8abb06a60fcc1fc8595200a064425081bf00e6041a250c04518f62aec55e83f9200a31fc0218c610942417464487eb0b8e3bcc6334353808631840228c7b06a6129455d8abd200a043a1a9cc7f008631840228c7b06a631dc8308e8b17da317c644848b1002207c2048842a0c32fb483081270bc541860858bed004a178c82fc1df037d417625084a50bb92ff60928bfca0b706ac14c81e709513cfe2568f3f094d41162da9044a0b315642a9850c9c83164c72044d18a16080410184d0a0af0bec62e502b864240aa82ac2510abd414e2d68ecea0234044394505183ca06ba827c5251f693eb672e84471f59413682685e3083610742b3cf1b0acb159c2798564a09b0e5c23583951d02178a825c5970c0d41260bc8c4ca08f3acc216504585f6187a821c12702191b3e3678736a0830bec68b4e41887e0dc47204ccd8b56333255ac637156940fe25b85c8a07b3c443a88ecea077117406f5039a032172281bc26501ba0a5a1dbcecf09d20afa13dc6810dda1c7c13d83b70b9940d62e586ed0e2940ce1c3838d0ab940c629e8c1ea05f3f74767502d95461b9a815c48d070e40a635e86f8a04f117c30e502583ce06ba811c35f065140860fa82bea03f079c269501d8b0e0a42809d0130e993fa67f4874aa03712dc24650198dde1caa80bce451d9d405613280f90525404e37a854aa0233914307500f85b23cba806c7110c1d402e3888548a013133401680788ba317542e88594a00f042c802c0e501c6165276fc4d31dbe1362133c26704023b92801c0f105561a5c3265001824e077c15d454f8aaa153c2864e3788da158a556caad1c6d3ffe1ac833a9c7b151c71e4ed98a263b627fec3450c6d3fee786865a9fd703047f540e781ce16527fcc18f03553fde078800701313fd62ed82ba9fe718fc04c4083810603040524ff18ad215c47f7cecf1cbe0afa7f6c1e303553b6676c85fa9c7f00f471f4feb8106027a7f4c6ed0b953f9e1d0839d143d3f9626d8ece9fc717347f0c63b0e513f7e2b682be995700c401a803319553c662908f2e8e8f3c64301435386a61d1a7eec6ed0e953ac60c2819c8e4b08840d4432b8e4a0cac4aa844f1dee1d243168eb114150cae1958a0c9f1715fc77247259f1611443928a669fb705b46274fd98b36098472d843189f63b92195cf79065610c47ea4fd78b56185a7eac2fb1fa90f861ce83e09fab0b3c16885870a06187a7e9c51b1f3d3f461b5838a9f9f16843094fcd81c2042a7e5c25b053d3f26081829e9eb3101c7ac4fc78b423b327c5c4511f153ee6375862f1e221d3c7dc4fc58a52396a7e1cef712a91cd629c87349f830d9426c4fbf8336123a7dec25b0e3d3eee27782c69f730bc430a861309d215b41634fb785f23eda38bc2d90e2d3ede29c86149f1710847c54f7985f63ddc7bc8e5a9f6b166c72d4fb385da07dc38d4fb189c217fa7d7c13305893ea60cd82789f470e7c2144f9f864212427c7c25f05d23e8a7c5c72514153c9e0db8e6e8e4b1c944f94ecd8bf63b343094f1d856a3bfe17e83049d0b00ec01c828e9cd3340c4aa472592aa1c94681c2f70b5a1b8c3094a8d882e340a392c725146e147c2208e6894ff13ac21349c58a423e7a392ca8d14fe3bfc22089551eb617a44e2813303ee1c2c3928e85073e0b6448549c5938a269c2d8839f1e393bfe54682fb1d87188431185871d85345e2da862094ff2a3468b8eff1eb611044aa8a7f1e3a0e7c4ed4f1d8bd23eba53fc5b10b4e29fa77fc2fb1f52188a68bc5e9151a11044aa85b5138e3d6c310840705f6105c5248f851c921b9437586d31e223e2468b4edf8b6e12b2546c32b151a119268ac5b71f552a3654689f29a0716e47d54a8d94160cac34c84670882255468186e31519340e4aa85b91f56283447d8f2713b513260ff8305060e395c15c8dd70afe1322546ca8d141a0bdc3094a8d8b5a169c5464a4d84b63e72195c46908ce1184505832b13e5271e2da8faa865711047c2836b084e1b9c37286eb0ce23c443698b371f0a17a422089551a060cac52689c687c3040c20483dc865717a42da8fab1a2a345c08185b307c20cac68e8f170a7e12b41728f8e9a3b097c7c54d17935e04cc3854d158bd23ec2681c6d312aa0bec7bb8f93060a0c1c78b81e904823a245248eff11f60ad41308bfb059e07bc0ff814704ae0a5c03880ab032a3b7c19d82f3114a148410c802f13ce040c1ee8d1519de345c6818d1d0242073439d4eff8bd2096c7ce8a02938f) (q (ReplayFast.packedGroup 6 0x39047724a75951629d42598a80950b12dc54250a188fa16c40db90a0a1f70c8487d90ff873e43fa678caa30d7633c287fc36b085943de22190f6a1fb18ec37850fba05a124287ccef3020e03ec14950f78a2212dc1cf832106d61234816842ca1eb14cc2a550f382ae031c3a94c6b98d635ac0b08d0ea1e3169420485cca1df04b407e50ed80ee107a875c4b1151143a6094810aa1cf12d453950e5873e10b2871d0df0e55438601183b0a1bf17b41cf871c9e7b33341d084551e7a1d2286ec25121b7149c2b1468b83ee097c0db829d04723abc34550d99b72084c606501d8aee407286bc2e912c9023676980a9011a3b9286ad043021a049414950d389d23b3a868c5a10b5a25821d7c44d21a20a3421c843b075e0dc401550d1875a0dbc21b431580520c5484150cf834a064a866c2611dcd432e28884b715461bd480d837f0a9143267978f071e15431e29381ff0451431625b90c39fd203d2860c1ed09b1404e298851101ea12dc80950bf8a4a14a445850bd896608ca85dc44d05a5426e25b909aa1730dac2238e86a16f14cc29c8a36a16b182c73284f30aee187a859c44b08be1c8630584f90e4140d681a854aa16312dc17a909b1fba03d23a1c6730e853d567aa8ece970f0e545c350ad88b2286a787c5b1036e3c3c85650afa01e3c1c38b50ad896208ca810c25d05ae4082511c4b71445426e15285a70b95425e0f5909aa013132c804509186ba0ca27b4c5131ed1128e0e684a2811304ac0444bed89ea2fb2801c11b20053e862f58fa08e670dac399503d8b5a40f27f8c4e31fe10f862d983e08ceb14cc33a50838a7e420a829c53120a542360f59096a0ef046c8484f8f86b6423274bc1e920ed1a5e08d86968903071c74b424d8a4e0932195c453065511fe22c8f8e861f11fc18741898902062231ac4810c6942ae0f3835e972b0d8c5ca428383ca0a0a7f6c1251fd919ae0f3866a9feb07b47fa4eb1838e3ac280dc51120351c960f187248e1707740df44ff8bde1c2a001c03f000513de27b84fe83b7062c0ed4bf780762fda81ec2eb207a3af2841c5bb1e7d31960b0816518c93da67b4905284cb099484143f1823a0fc2854c5b518a10b3617d82cca14f1a8c16244db89b613847f74f1f83d23c7a0d3c1e3034d42961b1855b214707ac26c50a18e3a1a1c14e509f86c2107a84ec3550675426e78d84d686bf0d7c26a50998082045c31b419f830a067a84bc5570446095a84ac0c51d55424e0918636a12309d407b508f8a860e62846c03d019201e400e8324a117032404f4b6983d62da2844c09301221432843c1691855421606581eb0ab6095a5cac55b1729420e131802aa103147c1b58447070d3c9612f82a11e4a0afa83fc5bd0b1941f609e81391db5023e061808e9edf11247b743fb890a120c2c7858307f641ee1aa8336a0f327b422b89f8a0ef079411350759cca165c2cd88fca0e709847355071898a178a837c485064903960728fcd087941b61d38463086d41ae2bb8587052541a60fb8718a0cf3c0c36d8410a0cb02f455a40e781d2039a831c35700f108c61b1855509b1089e11384fb04613fd60978ff4a0c30d6419b505d825e176c1b2841ea0b70d6419a432d86820cb2800c1ed00f13ff61ab83349fef195c0c04fed81b2042a7a7c0451ff92b46008801900f10a26007801700f10a0614482810b290a2e44c8ad085070a040d5408981fa0a0c1458594810f021c044850c9e730fa47534efd86be0c9231cc0310c713a9e0948fcc9cfb110c5374ba78192022404f469781a609d4078466b86be136202cc0590d2e0aaa251c043068a126402c866b03710fc625180f281cb0fc4072810a9723038465941a1838e06140d04b69819639f25b2c36307312ca601a83491e051bfe1ea8af28ddf1bbc37f4ac395862ca45b2827715912b062a38b16953b2b0408e8b18944712d4511492784e6046c0784925890624941908a9c924b12dc25983211459248e2418923124e12d44924af195e22e441a38ba68ecf2da43b38b329d2f09dc7584ad3824204645694bed8a0e120c2438d79037d2ec632580f2973b00ec01b822e8d2b3c0c2e38695055d2e3e05a8acb80fe026249ac4871fd924be49a892e95872e3c565827115852e3e139827516552da60e981cd16492d9e01a803316592bc61a7834b171d1f2e0c287ca959f2b3c3194aa5816a02f45524ad58c6e18cc31f8ad18c8e3fda567c64701ed2b1e14388429567010c01f8ab2958b2b145af81c916992b160eb81cd1671280e2418ad515a22b1c5628547159e1264501441381a6104a54ec483146628be51384b1145d24d625889349087121c1f9481f96d22d9c1c08a9c901701140208ae89003160c2c78483090a0cdc20047eb978e2edc2e38b728f8f13bc216478d890e1e1e0f381aa8d63146c1908e968c9f2e4c1df8bb6849b09340f6855e8baf120c031806109a512962c1857b06c61f1a1fcc5830af63ce21f9c1e503550d4e5ce8bb107aa2bc2191c48300ea01cc269428d827e04ec01540f58a62168476740038082000c61c404f9d4e103a002c357083d000e0228c7b0646000c1fc8c7680070a34612804518f60fcc1f68c7f07960d4c0218c61077e000c3c380050532317c24582751912319c2eb900080070efc1e58003009e014c13580f50947193c355840e851b) (ReplayFast.packedGroup 6 0x46860d98ab49ff7169c8d046d588fa3fec119468d85d6097c30685a70206467477f86d505461a32199c4c70b7e14ec19984a6a3930bf48b7513785d6097c39587290d36391434282c7226e3c528e3c0f50e9a1bd429890c30a96471615182410615197623d83210cb9458617580f50e921a6c22691b5207541a629c9068a21b0bdc8b04389a21a054c1c68388a033442480c909aa38704b4149518b8b4245f27e5c2a51f953ae622b8eb89e1711ec8c5427b854a17bc13d84e109ba454c7854f5589b63d5275ec73709d239dc75e4675896a06dc33a51c183ee46ea346c68d053d08660f882450431456622791588ddf42f43778ec0a37f169c20484571f1146f62248ecca35305646b05105803246a23e3c25f0bda04cc87d91050f8d038e071810ea37746e415f51938e96464c38e4f9585b63e548dccf070bfd2ae60b48ab8a02f115c566437186e2137427190170bf540e61909038a36f14a430551b5826213fa8d9c57d09f210f21dbc2d7076d45868ce845b0da6458213dc5e9054a0b6480790c90e7a13b413d51b19e2213fa890c5130bd217ec7c8873f0e7a2a8c3769120a35f1a0413c51ad889e0b4a8d5c5130bf546a602f80fc9d7f11f429b8ebea34f07a475051a580da095a8bdc53122f53e4623d8f911ecd468e79a8eb3219d468679b82f5228d431e12890c6a31743f48844389812a0e227f8c5a123151c8e39180f4876f0a94175825f0b4217bc1db8ff104f54636175825f086e10f42298131231a184a8bbd17701e9467e2279174849b0794762824c9f3f09447cf519d88b60f8253fc73d0e6e1c7c77c8a7ea33711f48cd4fb18d3618b47d882bea33712d437948c989fe232411951998a623da28cbcf0d0465465673a87371cee13fa8c9c4e30c2d1f1e3e382c6a3231cf479a518f88a62b32890c4b7224140e625b90392035463672f82c6a3171164566452f836e14ba566c2e904be17bc1cf813321f610bc38dc4ef09d62b3438d43718bd21c7438f87490e7a0dc287dc2e904be04cc87d51898b423bea379c39d0de5461e24184cf178d46165a58702a307066c7df86f704fd460617c8ece9fdf0bbc29c81f71fdd3cae1ce84090c763caa8bfc245202545f629c917b88b239ca8bcc71f0dca109a8bbc4b708f616842f5874d0e962a8c37691210e3d3e7e28d8f9f19fe06542578ec50abd45d6292860aa2e70b148b8ce770de115a609982ed0ad1440e09985ef1f6643ec34e9103085d1c8e3a4869b20410b0e16d82c30e4545be12883069fcb140c11643719fca17ea09fc13f06e210fa8b6c52704593e5e1b58f96a2d70b6c78c4faf9cee3eba8b4c15102ae02140a1516785da42ba8b2c0830299458e2bd8bf7052145863a586fca2bf41b428091409c33384c70c85c71bed0f2628d83c8a2bb118c818515b8a4a1812161cf0705854566732857d0afe05042278ee522af142c21e5155807600e414b515384f61a721e4c2a306421b7c3648f9f19fe06542e3828f01da0f228a8cebb0c25453e2c38624a29b1d0473a470988fa14dc0db87089dbb3b7411f4e739ce608fa7dcc13308b23ee421450338a360c841b5853d0a4a3144229823f0dce2a8c35d903319fd452e811832906b61572819c4af206545267718a7e8aeb17ac2ba512d8bde1a6c89651478a723b3a80bd0170e6d0ede34e83b68aeb3fc42ba871f1e220ede3a583b69fe313b47f8465198de05a46b743ff8b420ea622c8650866f0ffc1fe83a9066d45166c48c7f02c2349a8a1c4531eb545062318c1ea25b44b438e4d7198e234640b08d70a27f0d6c194513d8266433a89dc53f094d1bce2d28fe10de544e609990f6a26f05c414f4dd1873e374289ac14102a544ce36485e908f633fc190871f0b8a0f0a898ceb31ecd1cbe12f872ea25f17a41ce85aea25b13b42b882be8e5f0e74397512b80ea0e62894c4451f45439622290e4a24f0d3c31b4fc98b663f22892c8cb09622332891c5b7094d08f6021803f0479443e190910ea21b11c40a8840722190ece1d985cc8e5f16cc39751218b920ed480d511f80960134256511d84f61cf4301427b8b4e096c13d511b8282433288cc1312199445e867815f047d14be29784b50b46126a88ac44d028240ea39cc44d02821ce2889c0d301e144460188035078d16be23e85ae9cf739ec248510f878e3f44076809502991516190847b06d6110c28a8aa30d761c1467f8545070d443607683c49b0f0efc6c35029a0523f42871c47b21c519761e186cd0cb9442e7f090f09fa3110c7e851098642406a379c5a50de5441e03a807309b1429e85390cea20b1a74216910389d61c7a2d7c5af0e3d3b2e11c8ecb09353e6675786f50472152c0d88f9883fb098c0fe4569873e14cc0fb85ef0a2a433c65385690ae243ea880c53f0b7612a287fc0db01f943ee2f786e50dd61c7c78884ed058d43861ae8324a19f110c87f4ca788860dac6534c599b1e31640bd8cf883fb07f48675087a1c2050a7dec03b006e089a720c14301b6055a6c5c027028535b607381429acb110c87d4d118b4e3ef2684c0c7013d329e75f90fe98db05141438226989b3134676817b1ad9319662a8cf502f6362a5f4cbe9210e34425f4c16502c231b25edcbdb1aca33ac0bd8c4a97b73194684816918512a2e6468ca702f63072540cbe9179605ec5ed44d189a2)))) (q (q (ReplayFast.packedGroup 6 0x1936239845f0a5f0ba43e38a42898704fc06f89ed098513b67a4838a898714bc2a185a704be17bc8718f911e161d1c89684ed08fa13742fd873d0e6e1b243768e77078a0f0c2e685c906960a9c26186af0552193407880d31e2944b62d390e3224317bc12f8fb58e3e3ed2785c5a70bde097c87180df027e102479a873d0e3e3c2c7fd8a44a1c7037c29790e3081204fc2d3825f0bde1aac32e8a7ca1c704fc3558a549f6b1cf473a452f9f6a037c09f85a704be14bc73a873d21c60e745289121148d438e22685a704be17bc5df871e87bf011402083de9e1711345df452f81be04fc29789ed873a27b2297cfb501be04fc2d3825f0bde3c2c204852f151e40e453e4f1585d20b1a297c44d0bde46bc78a85290a5e3852785ca511e16291a818c25f05d205641634fb5827e037c83685a704be17bc7da8f912062297a836c39f073a29127dacfb5027e169c537839f1ff53ed609f85a704be17bc22891b71c2a3ed41cf8f150a5f0b5c7f040df81be14bc8a08501089a41b213dc2d904f541a60b28d2a9f2b14847ca40df8a5e113469b84f908ba037c09891af20d1434e0368398a0d304fc5098449232923067838cb48a5f2304514852e95732a8c67f452f8a5e11244608ab908c2307c27991af13ed1b3e7b386cf217914be4608ab90b4e097c2308f5b183e13cc8d789f713e6144c89085fb0e7e3c342978a569f3b169c12f85ef0daa3e4452c85130bf61cf47ce8a568dab169c12f85ef14ce1b545314bc3888a3fea55cd0690882118423a8e6321a62c7c55c8bc2a1a70e7c2d3825f0bde1c7c34e8fb28dab12d436a47478b4e0a9416c87470b9941a61cf90318b4e3fea7f8c387071a11da460c8c1027e27e2460c8c11fe13fee17487c6996b097c65a4ff1827e3fc42228a129fe30e7c2d3825f0bde3fc473a873d0e6e1c7c77c84eb026643927f8c13f14253f864678f0b11953eee49c892b08f63f8481f48c188a245d417488c09f6b231c16b8fba918311442d3825f1f6a46dc7f8839f225a1cac8c7813f0b4e097c2f78f15054a23027dac4510b4e46dc7f8918f1f693fc609f8a5f118e3fec7ddce650b3624827dac13f0b4e097c2f7839f1e2a0a9416b88c121c6232a78aceff12723c2c4954eff88a24312460c45111821732514c461206115d60fb82be871304c41c443b38d363b8c1d943b78a62152209fc13f026641a21b8c04300820a8209fc57506e20bac8cc83b7057a04fc07a874d0a62432c4eb48bb8a62432a2bac3b7057a04fc4ef43b39f7610ba1b8c3b30aea0edc17585a704be275c28d89df088e3b3473a8371084a1cdc7228e7721a515d67f883b387660edc15e813f0aea22ea45ec1f71f6a0da48c645758b4e146c23d83b7057a04fc306825f0bde3bfc15188bd0e9a1d2c3a4871f0c5a0e6c73a84410ae922f617585a71d9e3c542748453226e17342038473115b11344ea457583ee3ed41b4918d13a90ece1db82bd027e0ecc3068a25239222b21d9c8bd07660edc17585a706d6148c2ba8a2908f6393a2bac52306d60ecc1db82eb0b4e097c2f78443073e15d44ff847b064218ec37886b70922084c1c548bd876e0af409f83b311770edc4ef43b385b60eca1dbc2eb117603d43a586ed0e920edc2d3825f0a2a1144732860b0b3614a48e384b722ee22f4483c723120d45de2218bbf21bd3ed62f7853903ee1c1245dc3b705d6169c12f85ef11763ed48bb8ffb217e46be228860aa2ef11448ba890b218b166c7324ffb84be0a940cd902105ae46bc34e4fb5888645441cf845108a61974460c40708e522ee45d86ab144922ee7f883b7876e22ec17585a71182404c8e290c4918311443058e650a52166c460872312310ede45d8fb5117611448ba860b1cca14a42cd88c3076e246a7daca1b0d5711448ba46678d56199a45dc2eb0b4e097c2f7844b0e4245d43058e6508a6117427c85290afa166c78a918d0e9613b40fa86ed0e3e22ec45888bd9f6a22b245dc39d117a45dc45d4fb5a13621f27c4cebb0c2d3d560818a429d7b116423f842a97170acc5c347298a523ed2390c44b0e411a3648a8f89123d0ece2d383b283270a740d8819289b704b40a743b384be0bac26d8f2f1d7a3d5209fcffb027e1a3422682eb04be17ac2d385c30e52474c151916105fe114c5c58e211e2a1d2c37683b30e3d474e3068efea327019c07d90f28e53170c226830b22c2114c79b8f148d1b1174175825f0c1a169c226903b08e63bfc09884070546173439587290d363914869413f9ff61a3409f919323a618342e1825304a2113477f91db8576019c09590f2a3270bac8c980f50e961bb48ed82a521e227aa8edd10d122945868ec812f08e504fe7fd91d31c0a094412982550c1a0bf409f4e0588ba11348b08e048ee701bc03682ba8d1b1dcc34689eaa3270bac12f85eb0b4e293c22d839d233a1b443699192a3b311cc84f84748ee71dcc7fd51d7843a088c286413f860a11741d3844d027e11cc684841502ae1fc47505161819611d2702c45d089a11cc23a841507311dce8b08e0523a611742268a0b08e609441298255082a10643b9877100f138168e9820708ba0e9c175860d089a04fc77f82fd1a12381486c91d5850e055a8e9c60d23a30bf418350d3a1a60b1a181c2fd0605473e752830aa39b036c87751cb8a7612aa7fdcffb13ed) (q (ReplayFast.packedGroup 6 0x255a7f4c60f0b5a26227f0c7490c5a16642cd8f35141d061e2cc89dd1eee11144ca820b0b3209ac50485311ece1cdc7228ccd030d3efe29886149f7707d416d90c88417082c7bbc59b0b32283a105c20b0ccd3ade06583988ccf16644ee454588ae3972105c20b0b3227d426e8fba89771664504420b9f76166450489951eee08fc22289950b323d9c39f8aa308a63ada0c3c73d0d921cfc35d8aa3088a0e7c28c85e9064215147e98cff1fa20f1c1e18187097612e4105811d033a199c2084eb79eb63adc5024fbb8b3228427dac44919fe162c2ff4f9d8e7e3d9a7bbc44522613d561cf910e93fb0c2c1408ec4932b16644ca89fc93af3cdc77749c18b5a0ea24cac9d7132a16844e08f498e6e391429c91809e5704c48d14f1586b2079c26c4995932a27fc5004eb39d663cd2785c453087d26564a980df1329189617d8bfb0a06189221fc57f0afa0504772850b087d35b629e902689bb15f42bb845f09ba409a4e0cf351381332e39b8e4505e2184a4bec2fb12f927fe17d8f769383166c4ff497d9382037c4be4c1381be26325e1c5a11fd246225dfc97f01be270a517c6630d5128b65128a33096628b2511ca23145d29e625a84b114f12ed6105838a975308fc8168fd29717118460f84f3235d2dc6298845b0b56183a5aec35706712c7e128916c959b42246b6408b8116050a527c08318dd292e1b19000948f321c0b08d2e948716ac77d4a3f84b61c723e5c1c70f9527b62cb8604926337b465b83bf1bd1245667f83212051244620383bf1fe123de317914c91730dac38248258b22458a3e3c51d1f7d0a0e0c782828e8f14747df819b16b91bce2598a768dab0c2c12887528d5f1124397468d8616158c1588b8a89bb11342808436898746bc2798e650aee1872163c39f178509ee2dd913a81db04c40a640df8bde097c2d380df098609ec16382a509ba03b2163c409073a170c35740ed84f6130c07680df027e170c3468449073a110412f85ef0886247c22f8f5b08e647644988073025216bc17381f7036e070434e82c723523412346c4491279137613d80ed088245d48d78e6509e614a42bb868d0c3a114c26e468d84f610241ce84c3027e169c12f85ef1fc23eec16b82a51706442a13dc13f01be03b426186d504f604fc06f80ed09861b5415284410b861bcc3a3868d08be3d6c8b091d9149601cc0db81c11b911d1e06f80ed098604fc36a82a50de611042f791af216a14a417288a105ae40845c191528de704fc06f80ed09861b542208a5522ea294480c8a468dab245c2218449122242cc48a424d84a20932357d0f10e561c745b88bb5025e14be87682ba89ff0b5c46a44c381da112426144dd88120e7406f85a704be17bc29744c3898603b422080df0b8613fc22f84dc89ff170c06f80ed08823bfc2d3825f0bde1a341ce840909ba114c5668f5509fd1a362218a42898703b422484c28a5f040c27fc3e10da21c745da8f8115e9130e09f8eff142503b6076839d09fe037c47b84c301be170c297868d0a7a117c226902723b2458423985770b0e470a346c52f0986037c2e1845f089a11d48ec864d80ea434a297c0ed073a0e7c06f89e289ff13fc076856f0bde0a9416c911c89ff03b41ce839f0986037c27f85c30a5e290c48a845f089a0a948b08dfc8a5f11448d790b31c2a14a448882d7117113fe06f84c301da0e741cf85c31dfe290c22f844d09bb4584239847523b20c2c1b0806d232609441cc43df8a7a43721e2c1e306150a9e234855c81db169c07683c50a5e13742fd873d0d921b4c3769111078617342e4834b05520a9c32683df176a2efc23684fe8c9b169c26e85fb0e7a1bb42e682a7055217241a5847d0986037c5da8bbf08ce11b47ad8b1f17522094832452f81da169c89044ff963e41945d443c58b4e097c07680df08120f145df844d0b4e17bc12f8f9105d21f1c51f43c58bde3ed2076c68d0986169c12f85ef09fe03b41e2871c81db03b4346852f0b4e1cac2e682a511fd03b6346864d098614bc2d3825f0bde13fc07683c588fa2efc233844d1eb63fec53140ed8e3a18ec39586c70b9a0f1415180ed06160a3c128825500761d4c233906b18a113fe326852f0b4e097c2f78bb51b121c7c38e863b0d3a1cac36385cd078a0a8c076830b04a213fc098815b029a3fac63f468d8d56193629784c301be169c12f85ef057a1abc32686d50e3a1bcc368872b0b9a0a9449b919b126214fc2dd8f5b204e114c34646d58b4e2efc5da844d08ce3d6c7fd86d48de7193415e85ef04be169c261852f0d5e1c7c38e863b0de63cac34e86870e561b1c01880ed0b9a0f0c15182a9054e0d2c1858305051e0b941b88747089a27b42338f5b1ff63e724f6c1e31b122ad405580b504ae08846094747a36a0542326c2bd0bde097c2d384c30a5e1abc06f864d122a0a942e6872b0e3a11f45df89ed1769193606f82bd0bde097c2d384c30a5e1abc527864d0e8e11f45df89ed9496119c7ad47478e3a18ec39586c70b9a17241e282a3095e12d40768a4b051e14fc2dd81db09511abe8d7845109e614a45df8e650e3a18ec2bb872b0d8e18742e683c519960a8c07690f3061514be26180df0b4e097c20384090c9a14bc2f791af08a242cc29490b5177e0b9438f869d114207d481082c702662442326c5a71dfe14be326844d0a5d) (ReplayFast.packedGroup 6 0x3dde51b8a3b096e28aa7b7c4610c413c861b08f209ed716d48134f538996133403c4f518aee15f42024f498962265a79bc05f00c6107a78ac53f0b76447a766c8031b25397e2629122901b148440641df83be3aa2430c999222a2182202c049009a10123f3c7e70fca00aa430ce5f1332218422d89e690c3114c43288611d99397e4cc82fb1332114c16a442f85e23d8472f8bc886db0db42174f0b81b23e9a780c04d20c53bae3b983009d9b05042684cc39c12330c1df8e109d8304cc1d0842f1c5746c43754e078a6e08e26bcc1e904ad181629481ff1f161812397c4471ce90bae175872e9a6f117c1d74c7382b631ca686cab90e99330612e91ba95cb16ac22d861693ff0b5c83a49fd8a423eea4cac39f0e3d261623d85190dd23cc24b5c48309a922f678081808af315e439b485f9e6a162c7e946758a263cba11cc2e7196a06dc57282388c4b079c0d4461d98d235a40b08d0c8b37344c0b08c6e859b14f41664575810a00aa21fcf6b085510265fb82a7895a3c5425441879e0e15d206bc995030e035c21f82a708ae3d1a06bc61d030e10fc15384090b4a035c4ca859b0aee40e44fe8d6d141518762cd89f7087e26540c382a7081227f22ccccc10782381a153c2a7087e035c0c389950b32166c2bb8a2908c2189430e8f5b0c4213cc28184cf05ca217c45e8959096e037c4cb8675036e226c6ed8d790381217e4ca8187087e0a9c06b8a290aee11843128f5b10be255406f86ef132d0a9e06b8577054e400421f89ff030d0a9e21f8187054e34dc4c2896a9a6f061c21f899510be166c0c3843f054e2172609cc671a1605846b349ff9322037c4a7498581be26ba42ec85d12d922f64c280df1391217606f89b08f97010c3e544dd874204cc217443f854e035c0c3857709ba16346b68a2918a20b94229898f13aa274c21f894c89bb035c153898f13b607dc299885d09ba275242ec995117a14642f4847b06d6111c3828f9c854f27fc06bc2a701ae2782425c0df05b6224225fc53b1e7d035e06b89951826217467f40d7932a061c1538c131a6e09ac4f08447097e12f41cf8f350e7a1b2488887f506420e7c22185191e6a468c39f873d15461aec364913321023f4451983c301ae02e408e884a9a6f38ac69b82a713f13aee06f89789a6f34dc1538187133e393606f895a9c570a9c4f04df98a4e4152665c98701be272a609c2a70b36284a5dacc1313a110fe2d283a104be440a153c187054e10fc533c5a11e923cd2153c2a7030e166c1e442a794ce3c2c1534a67854e11642cd89f712a2275c21f4a63937204fc4bb49fd86423cd47a98f6e90bf442442ec58b1e69184e17a91988af33914777443f854e15e41538453030e253409f843f131d15e622c89d4894f086c05b82168793184c4ce4369a1963cf2153c2a706d23aec5da42a7854e21745da42a7854e166c665857913390a9e1b489950afe061c4fe83210a76217c2d085770a72183c3a6874b054e2a8c1e484fb19fe395c25784a7179a38ac7148df908d2287617f856493fb061c2d08ccb0b3614e4307874d15460da44ca857d1d82287453142a78e9a2a8c4ca853b22960c8467f8e2b1c5212bc153485d8e9a332c2bc818706d226542cd8aa32212217242fcccb0af2166c4ce836908861104665859b0afa27f44fb485d9392217442f90bb14cd34de2be8a1c99970da479b8bb5830e16847b04a1d889a27f60a091571f49257e203838d08f122ee08f81811e020aaa2bcc1870b3615e4309c13f12b115e617881870b420da44ca851923790da64ca81870b4227f41b48579027e14641788ecd0c261d340c389951176257a2bcc369030e04fc50e85791111287650e836986d2263a50ec18713fa26542d082db19963cc24fec3690b3626ac2cd8187101304fc4b14369917a20241b4857f1eae061c2d083691ec60b94309874d0a72061c4ca8447219615e450d4369913e061c4ca851908f615f44fe84410b4217ac29c81f10c1e1d3438283691ea127f622389d493d314c44ed48bd8b36277a404c1870b42265428c82f91d99199e2d091891fba40fa0c3c599202e284433389951eee061c39f84491ecd15e62cc857d0af615e42bb852704a23ef4185828105620acc45e8ec5170e0e542af911f09a9061e0c38809132a3ddc224832115463f4c67f84af05f226547bb85190d7626a423d85e90b3215f42bb8eeb13d22814273852d094e0e2c5e682131c1927a6382836906d627d422684371a6e114c7eb89e8830f26540c38aa313fa166445349fd8a4e3e7a4d4c4ef176920360f88e4c90133ddc4ca87490c5a3cc47b390291fc2166450e81870b3220244068f770afa15ec2bc8577217626a416d88b304a227f480c44e98c2a184c2748fdea053111c7bb468d8a4e1a3280cc527101a2024346c2510d19405e0c38577200215dc0c3853d204e16644fa8187145216644ee89e913363fc44ab500185f616327f8c5b3202d3b3e2d6861694670e7c1908443078d22f62938ec50ac512ee19090291fa5082e2268474830f061c1058599097628cc50e85311fe222f48688599135226542cd8a391012203476787490c5a3d9c22082d2917b3fc41058599097628cc4ca859b147214640c38a1d08f615f44b090d12332414c22088bd0e993fc617c820a89773ddc105859909760be422485311ed2))) (q (q (ReplayFast.packedGroup 6 0xd8c5584b6786823c0a5a3c3451e0503de07b86471fed2d062438ac50e4a1d9a59fc85b125d2cf606986389667075c0e781d516662b1c5b74b31890612dc25a883896030d0c55a4aeb8242044c575492f808a010c5a0492d823e2daa0dec1c5037a1d9a37fcbb30dfe2e7a491c483124624bc20984b7125924be241892f12452bbe27e84f50906133c86485628377147416d81ba9563120c5584ae98686424a558c55b1c5d2aae5808b9287b7239447f82db10f50f4e5e38fe117550f3e5dd8b9b07b62bba1a9c35315560f3c1e98ae895572e641ed8aea8aeb01240708574950f3c2c200433986ae0ce2541c5830b1e260e024804d080124ce44c8aca8aeb121c24280370ae9233603f80b7013121d639585c890c701f404c485980860734319400980120262400c5910af60a4c49a47d5867a432457846f384263ac2341c4fd09ea439c82a855e882712cc2588a088473104c0ac815b155506d611c82f3036916be2a58ed70ce906d62d781b4847308e40dac1b5061508e611c85af8f761efc0da85830b22121c2bd85af0bbe178427f81eb0996094412a8079035204b41488ac311c516be2bd84f51cb626340da8591090e2e142d7825104a622440d482dd0522238a2d7c483130625fc7dd898a89ff160c241857b1f4e177a209cadd02da2ac21fcc1f523750c0e57189d109fe24f211cc483090e070c5a78239036e120c42c8413037d08e611c8483090e070c1fc8b4e847306d415e83030af613d472d8583036a1a0c2ef85e106ca16bc0fb82bd0906121c0e18591048238bc1288b2d05221bcc29b81b70472418c59246f3890629cc46687d512651a0e2418683150e037c41546838906121c0e18b4e8b5f120c24381c3169e160c2bd81b5095e177c2418a8701be20021fcc1b7132d0f365da8a3c836b06d45e3885b036a13f428384f509060fe42d7855f0de62a0c4c382b5036e210c5928229079916be1fc82a30a0e1644241824105fe395c2d786831506261c4e5884b8b6214dc173868a8d0707a4425812f0576164428382ff1cae09042bd84f51cb606d415184fd0aba094412a802d06c23c6c79188750ef63ed434145af83d2212c09781b509fa164427a84830af60ad48aa86f30aba09541b08f1b20fa3c8a1fcd017056a16bc24382b7035615ec27a8e5b07f2141c2c8848310c60bfc72b8b8505b23d244e148638a0e13d4114902910c60b745aa4863848a40a2425c1b50b0615ec2ee884b10c52a1e54381b71315212e24381b509ea13f42af825304a206a42c8850705fe395c2bd86070aba160c2ee8b35178e2cc44008b8504262a9c425906305663e3c1af4863978e1bce80b848314121bcc54145d78bae2f1a42dc483090e417a425cbbf14f52006241906f1455175e5a784991741104e3df81b710b50fe6241906486bf2f1c5c9848b16690c8e56b8413160506d60da835f056a1e3424188011de2175c28384f50af6396c114832310962e121e6ca771fba24e2191c06b037f141c2c8906a836b20042eb903f03da0c8c71f835f056a1e345b384831de20fe41b1833d0bb6170c24381bf0a0e164427a857b05fe395c72d81b5079a2d1c5a28b41164a2cfc5848b3d008a048405e886316f22ddc17389d096f30b9c4794b7785b2270c0cc8ab490c7263447182d912950f362bd84f51cb616442838e570906010c431897f13062634471894b0a22097416c8b2b16f6071c1e648638af613d472d81b70b22141c72b8483151224cc4cb82d905ce2dda0dac57b09ea396c2418a8310c629dc4c389391a3a2a3c4e582d90a322cf45bd81b5079920061af84f50af620043fb82b904aa2de2415ca31036e2592400c35f0996176c241848703da06fc81c8f9d090601243df885b100206dc4158b4715c20f545a04f9d86be0ae427e84f50ac60e5c2bd8b799cb64022425d06316691b3e469889d109622da1afc483099e07b47ce84d500ea0aec827836506be121c0df84fd0a0e164427a857b21ba158c31282ff052e395c23c844102961b3c5bc8a972216084c544898d036e2a62885c48316f20b6c4a589c3132e273c37789ac8d9f120c46a88d3119623343678890a04319cc10d47d58f8e45c481046838f3e1a0c3ea50f186ca4322876c1ed1f3943260f5896a9663120c86488ca965b121c7ef4a9796622a5c1c08b2ca0c72b8c831893c95c72b8c7dac2dd05b623ca1afc48303da0d7a5bcca9f16f20e045be4b01890a0c9a579c5191f69193e3278ad695b72bcc0ac8b00955f2b6c557816115f543ae0ee81bca1cf120c2438253037d438e2c1857b0bc1434e2ad830a8673120c24283ed0671432e2e382aca193234c25988cc97bb2f74807889ca0fb216c259886ea0df28c42598a3aa0d741f47725065a1d629f2831ca7d033623522d7c4830b5d2dfe01981d11569141624384850a0916be49584b112650f365be8b7f0bd211e45898441017a04842ff90670e7a0f342d7506184ba0b6413c4b61966a2d841078aa6a0ab07840de503f890601c403784d2a073120c2429060a02f120c80b4505851a1412814c483224940661ae906ea02f405c25b84b1150d405e24190e714f53f862a38b609fbf078c0d44ac1963a2b045864fdd8336233a341c25d03ea066c381868304f13f5e22b8fac9f7712cc8c34fa78bc20d947174f9f86ca134a7cec36312d5) (ReplayFast.packedGroup 6 0x194035839900d2134c3ee84b11c6900562d8868a8023004c00a806b0376420a007c00f0f02369c01684f3006e00ec38780ed0022016c4388771208a0b5c3e8405b81da2d0c16e8759208a1dda008cda7006e00ec387801300d23aa429a80110f6e1d5c3d687af007b17a40f885370435004603480131d5214d401b803b0e1e369c0088771108e3c2442a401184b601a40098ea90a6a369c01684f3007a00dc01d870f0a8603b42f480110eee1da43b29045036e016c6ca848b1b99004603480131d52369c01684f301da019c0328037007601ac0088f23202e41140db87c517f2365410783b8802300ec6d7400f806e00ec3878da700ce00440098069001e1e5c3b7886905ba3aa415d87b51082066c0838e9a801f00dc01d870f00ce01a400782bb0efa1d546d3879901da1e7401b803b09e21ec43bf82fb05e64362278c06900263aa403380111bee373c14d81071a25003e034806709e20aec01c80370022003c7ed8305029a0bec0a144f1806e00ec38784f08bcf0bb48dd44f181da1ddc6d380ed10e20b740338065007601a403587bb05760a946d2819b1e450ee60fb8e0686f703b43f9437988a6119c11f85dd0dce12bc55c41bb9eb6118419a4155888640ca076c1bb01da0df40aa87e881db03b41bd84f10cda0de401e866f1c190de638c866d06f603b4278876d0a220ee42f38539007200dc01e827717b2333c24583790702402a38cc66d06f603b4278803b007a36f4337c3210ebd19b61bd80ed0772179c278819b0cdd179e3ca82450ea90ee61bd80ed00ca01a412b80370076179c3aa8da3077230122f3c06506f601a412b80390076368c65b82771bcd13c6032806904ae00ec41d87650f1609146d187851bcd0556076837b00ce019401b803b00d2170c27882bb02aa095c2f3883b0eca1e2c12282a51bba367c1098c008bcf0dec2f3866d048a42c43aa466d80d2019c2e182bb006e00ec3ca876d03360a946d2821117dd179e032837b00d2095c777874b0dda019c2e182bb05ea168480987950eda0a943d4415589e204fc17a80ed037614a47de8b9d048207fc0aa90130f8913c60dd84f10cda14a42f3466d8cda01a41bd806b0b8613642d080ed0a72019412b87190e521eb23c2c039006e084c13b8bd48e5300dc01d8511096e368481a8c031bca09c4662471986f61eca336c37b0f6609047de82450ead13c6034837b00d6170c26c85a101da00e401d815509e209041228fbd0eca1d643aa84b705de19b4861827104e632ba0aac5a103760dec01c803710761f343ca847b05de09748a387490d362f24403813121be0554227883089e303b43d6806906f601ac2e184d90b4214e401c8511096e404c2a5903505de1c543bf86df09e2123a076c1bb06f614e401c803b0e522d8c14782a301da168438c87b30f5a1d5c28884b7048a40d238cc37b05ea04fc3e6875922fe1f12076c03903762d8c3948b750a7200dc3b787b50f9e07c407687188773084c6f3437b86f61e9401b83b90f0a083c60547858f4a0dec337c3b9007636da1dcc03700762cba1bdc37b077206ec825904f00ce01a43c282bb0cdd1e1601c803b04e209cc658466f807200ec6d6827719750ee60dd904f0f0106ee0dd87ee86f706ec1dc837b108d19b612e8fee86f706ec1dc87fb0f321e940f885390bd614740cd87030cda19bc36f8e59006e00ec1bd8bf087731fec3d28039007600f48258b831b6e331c70683b903360c843c243b98bd61e2c42087ff04ea09bc2d083bf07723f8a3fdd04f0f4a07c429c81bb16c61edc81e87d08f5300ec6038d9f0916172a3d2c1bb0d5600dc01d870f0ee113c61388b7686fb165c7e243799dde1d5a0ddc2f903763f6c1bc41bb8376111c8cc87a486f306ec29887a90ff611247b441bb8376275c403421b85ba147c23d819b043639641bc89c50e7e19c472f870486f30de41c2902109e1086e16e851f0de21bec36f87070ce61cf410d837d138906ee6ef89d70ebe06ec4eb87ff130a0b743c0498583e214e42f58f31130a1cfc551902b06f639643c0502b9e621cdc7228eef0e7e19c40f8851f0436066c3be4e5f86f6086a0ddc9d71bbe2d8c3af87ff03761f0a6efc03700761c3a533c53b1cbd090e16d824293af275c8158a6716ea17e401685270f5a377c3ab4a6794ce1ed2815c9d70f651c5e1778716968700e401d8b430f6140a606b8e6ca02f14d441b4b6381ae2d8a804c03700762824387876e9fc3096c76b4eb39d6608fa7eec4450a3e3ad411f4fdb807200dc22681569f77035c7ae4fb58a62152a4f6c52513d93e9e4e2858b1cb13e762db84c50bb91da63b685350ed1377e3be885f8336217a6d3c4511e91301e01b803b007a369c603820f1bbd3d2601c803702ad18ae020862a9c6b00dc01e8c171c5a0e0471a4ed788f61c7a72dc51f217138fe0ba816d19ed361e62b8171184d35f669a8fdb19dd32966be8d87194934763db80df0fa133161098754977f1464290876490331eec40c886d01be1f4a1fcc52107f119b623d87070cda1c0a5ddc4511cc92ed63e382d723090b0612e84490a3e0b02161c44905852ece1908e5885830b648dc82c0972711448db4b7b88b61f625bcc4590fb52dde13a8cc49577146c8154aa596422a4e55d80b5015e2a4c7318aa4957702bc0418aba96d7120c242907a9563)) (q (ReplayFast.packedGroup 6 0x2a4053802100de3aa2302c461183d14760ea8ab4878b06a415883c486fb3bfc28e8f791256243c302837d0d5624e2302c13108a210c21bec5330a3611ec3028f790a3a248487b866d127607c41be88848e6307fc738451d9d062e4c28e471586423a547e9451d88a23de428e88cb08623de446981311ef245d44678605118e43dc45b451da2ea18147bc851d14be29dc53d84310262182451590cf088625fc372824504b60a942d3877f16da0bfc5ad44319cca182c2bf84308a3b1c5428e8f79033604c439887591475147639887150262066c8ba8f790a3a1d6451b451d896e1f1c378851d033611ec8ba8f790eb217b485b8f968e6345d43028f7914d229b425b87c715461cc484d89788e2b09ac13381ad1ef228440cd91750c0a3de438a8a691b82110c51b47158a3a12dc3e386df0e2a2032302cf790f3e09ac0a087b5089e399c8cf860500c6018402f877b0c622134432886f0f7e136415d819b096e0a946d5479f9ef205043da8fd90f3d0a560f381ed0529210617380109077016c1318ea8906f034449342bf85b20afa1b4c36b0a6233341b4874c89c7139c27191789063078c02d482b947e1d22136c47b04ee09b487e84909033048c02c481186d61cbc22390468be317c429d85250a19021e043809e901b091487a48078bda22e23ffc2fb1935086628b82188ff703241cc47f386b60e623f7c39708f11fa62da8d6c8b1714642c58cfc89db00bc01a844306d6145427687c88f9f116c0818eed0f9d1f9606382568fc316c416347dd81ba43ba3e9c2a30bc51f4636491908f9f116c73f47cd8bb60c2a3e5c2b506151f261cf91108b17162c3e447818f023aaa3e4c033006a124210cc02f00660862240c48104ee198c32580f08f8b09cc801400f801e3c820dfc00f037d141600785048f87003c7a947bb801e34da3dbc00f1e01159e00785668d1b003c34646d5801e1b52268c00f09a11ed600791ac875f003c1d747b3801e43ca3d8c00f21751ebe0078b8684cb003c13247ad801e3c7a3d4c00f212d0b4e00782d2851b003c14647a5801e2da23d0c00f20991e7600787c88993003c2644791801e1e423a9c00f0ea51e660078dd68cff003c33f467b801e19ea393c00f0e4d1e5e0078f1a8f2b003c76d478b801e3a4a015c00f005501e60078078841b08441068bf483c3024c1b941c183823dec0f085e28f0f003c1b08f128f0b391c0bc816719f51e060618eea8b0301142c0477f8bda26523bec2f31e4d004612e80108eef0114574477185b233023b7c5e910191db601987ca8ed313844d447658a36245225dc51b09751d7e22b8f828987114426147598a363592078c11101e11d5e06989268eab098402d47478b7a3dba1b6c3a306d91ca606b8f748e33035c80a429781ae0a5a149c0d70525167606b859c8e1f035c3c346fb85da440a345c0d721f119ce2f48f908cdf17b453f466d8bda329a2fec0d721a9179e2d090c28b2f2494555458981ae40da078c0d101e1160605e8b668af315e46ba8d9102fe316a2bcc5791c46059c643457982d605a463a42bf8c5a1a6c12e900f09c20afa278c5791ce9134e6958c8302c23632253c15b186512760ac8d2a87ef462424e901a87af15dc2be8400874f013402483a70b7210021dcc121023e17321dac23f205a33fa14ac0d705290dee1f48f808523049c083810d07ee401210dcaab15420e045c441bb842223320c7c00f1d0103b60078a4a80d706140d084b3037101a61a38035017a047c3194067868e0d3c71240659456066c28e826b040e206c12e81f505ae01943e38bb523061d1c37886fb0236075473b8673058a129c0698639067a0c7c1948db1204a382a032c065145614741038a3d057a206c5ee82d703ea09740cd851d0e7e1cf439b8aa30ce21a0473b8e59042e129c830827f058a0d2c0ea811b1679019625782d71456066c135820700ca3ddc83785250a76157c12981af1b6d019616b81f504ba17bc515819b0a3a165c4b280650b3e16e42db8a19146232d4173882b0a6e1a7c34e8f251e1a3b5c1eb8ee880cb09740338f3280b7035c148403b801e01e478f81eb0bbd00de00780cb16d23c7c2ef402d801e01242c04015888a3ad4872401381ae0bfc147829303c6063c0d4400f801e035c009825922a9004e02d80150a32004c03581f70bce03b401687bb0026019402d82db006e1d5a016c02d037603b440c801300b600ec16d80688077086c00980df00ca1d7c01bc00f01ae45542c3803700763ef417f861f09e6140c117421b80d6004c03282a3005a016c00a851901da21b43da81f705ce46ec16d876f20123ef478782ff1e2e2142035c4411e9101a6009801500b6230479840679cee32d2009c01300b606ec2fe40138026016c7b38014802706ec3d0802d0f9e169c07687d300ca0a8c03480131d52016c00a851908f617a439f873d15463c34376871f217a265c88084af091a173c1da87c280cb3a14007403985b63eb200ac1bb0f8a003c076806700ca00e401b8013007601a4035821b1e463ef475487ad051e1c3c12082e705460ad4860883b220214cc00a883684371d9410d805b05b61eb42c48cb484372efc02d41bb96c6003a02dc00f01ae00e401d8e6d1b4e00e4007803b051e0ad44348d1d102100b65ba800e80230b648e0400f86f600443f0800f0fca) (ReplayFast.packedGroup 6 0x305430d909119561674112800300e6186417d82ff17ea2b347548bbf154a2d045cb8b2096ff2dfc6c94bdd8146117c2358467182e31542f985b508361074042814317ba006418587990f652f7600c85db0bb22f7262acc170106028c79c82fb17dd314e6158b7f176a151c5ea4c1788ce055a5cbcaab156a303c19f8b968bab02bc05a8bd2886710cc84345d18b6a17542f980e70592174418ac315076130560518f3917dd2f76073803b07a52f565ea8d84970f359c67d829b1ac12abe2a38e26847308e45574a7f8226047c68548239a62341c2a38d22814729fc235846702a2054c0968fed0106001420f803f1e8a0d941ae80a315d2305430882ff1d1200d44118ecd18262f740e68c1697073bfc8db8b8301f929fe2f985431d0611ac233841b083a05440a9808318aa028c53f80c700c207a41258c5309fe186c5c34c558b6a176c2ea830b060a186c62a4a7f8106150c05180c704ae19ec110910514fe0ad402d4c55818e0bfc603803b0bbe01840268ede98a70c1c18280c70f59305e08f80bc982b31f46a8816d1a4521b61d086fa8077031c01d4865985621940ac886d1802151c6984803900634fc67d816f1ae930460548924980b301460b85471821200e4018d4f02c6339a401c15d1e85028e6158c150146151c4014c2f82b631d260ece311bde151c71d46118c2230740ad8159185d3056615886502b631f2051c0a310c924965ee8925188e0584673492582b6056461c4601818600ea24ecd8d093a354a253cc15124a129c3004c2b9d22358a5afc16302ce30aa0bcccf502f23152132c26516bd310e042809e81bb037414281a90b2a00a41d84191895a420c0c88e8c8f6b0a4c3da828e81d716442c780ea988333e46c781711a7925a62d285a70b4625a2597c0bd156a0994597403f808200fa039c07700e530de038806d083d135e1b284d700e701cc20f4c15924a33820ebcc1503ae367c0e98de0907704bc15d41dd83ba20ea117c4f50a0e08ba286c21f044a143261ac4f50a0e08b2613c4f91f0d2fce2798fe490eb1c7443a4ad19e8a2b425dfcbbf17e50d5e1ab833a95a317cc880827b1b023a7a542c47b08fa29ca144cad1051129e60998e5a84eb29e46138cbf04ea36ca53ccc2704e609c4656489385b20b744494a7194f22a145384c279b5232e413b8df297af04bc6134045806200d40178bd6807f011401f4bf397e6323408a8c9c88c7118c0a14c1583ae3052560c5430906133c5604c3186e630b60118d8a96bf32140b28c3696ab2d540ac815f1a592d5667281651aa92c9e555822715362d545af886f164d309e0f282ba984305145744c1f80ee0aea033c34100cd2cbe1a08c78840b2cbc10240eb81d61e5260ecc4102c2337a05ec0bd069e2ad2607c035017a303a60dc15902c605946a64bbf82322efa0ebc1d7039e075414c8daa982b0a6460a4c19a11200aa14cc29916c930560e881d91b41303e1a38ab4980f012c0ee8078980330046a24c039cd6161c7d54c019ac605646834bef8f0a31d46ba81611a3d2ae66248ab919d12e265f78b8897f302e40568c7c959f00c4567469583b21a525fac021165f00940a14ae995d21e145974b77817a2dda5f9c11b0232044467542898512050a431cc1110c631f25f8c381013201f463b48df808e237a5f7cbef02b6056460c4bef991a2f9e0b68c1c97a30a2404f4bcb97a22f9c05c80b317952f9e5f380ad18a52f4605a80bd015e2f425eecd3f18b605b467d4bd598fa05846914bbf823e044c6484b77815e31f25bacb7719510d6e1ad8b748b5f144c2d74bb598c6358c0b08d0696eb03245ba4b9d9942324c0b08c2090db35444368d849713306c64c816119152e1e295808690db0564691418b8096062a01fc03f1861083e107886c9707007c04f40b1817602c25bfcd3102c23222132c16902c234b20c5c2650056062c14b40b18162316a5bbcc9702c230925bac28921152d1e0228b4681ef046407b469586a21a52034c64700d12db61fa810e8e331c640834b6987aa209a5b3c2211a112d965b28b6703ae07246e34b6796ca370c0e68de096cb072c0ec81d51b892d8e0c58ea496b7143421a8acc9697047c5bf4b4382521eda59ec1d9224d1f3e2d587ce85530aa414f81170b992cbe66e8d3502c230fa574cae902e605740b78c2695d335f40ad8159185924ee56a893b02b2057c61a4ad595aa24ec6c34ad5987633640bd8d3a957305ec6af4aa195422ae460a837f181d2ae61c083831c512a867138c11070a38c253fc5870afe3d7253dc0c71af11e7e2d983a1088e3fea393c79f072a0e5c393818f04a60c22214c3a108ae10a2121c1f50485292e08b83d50821003e023800e947f0d440ec85c720cd275e00f80a4935300c456a49958196156c5b2498592aa0a94504493b82b638fa493c07323491c0e0cd870316963f4a492c0ff0c0205640b08c42922b201c3a648df818601e2466c8df119716b48be48c1835e409415b85e291570e841cf88aa917b076445cc11f10e322f415746f79f521bdc72c486f842621b624588a290d301c403b825690cb35146a885471ab1019648788b700ca26b242ac035006600bc5f9485185e60bb417c894a853b16b414e484791d6096c4a247bf91ce096c4a047b584c606a23cfc397072a063c2f1855b06111dee15a83048cdb))))) (q (q (q (ReplayFast.packedGroup 6 0x72459244998932209a65cc35121312d861af8b611145312e27e84f51896157a4b5c06300c225aa625d0ed0ac530a61b5843e983f045408f8cfa901320244d54559823e307a0b3c5f51d3105762ac816702ba311a0d5c1ab044d307e08a812319e5305660a8c1f189605b46754c1f82b60564614407580ea307a65ac4d50ac92e6619f8349173132be06f890a9957168481785cc9927324c4dd4b47839a2d1a642c1ed09b201d415d4af9a30e2b0c491491d8baa02b45f5423b8a7208ea1f5c4fb15f10f961f583e4910732ac48e4879990a267a43bc87910fa220c06f8876995b0a0c7724541893e1502208c34d082132ae48288eb01be236a653c245116d328653281b712f132762d08e7288ab27cc22a89e6993316cc7f04c97a10a178a649cebb14d932464fa8c8d81be254253ac5ab08aa3e2242eca5310ba285a538ca7114e9049e09390069917178c8428308990f19ec2ee4809901228e21e4c3c9141d32165088e4d13c131e62d0914690eb097443a431386260782639c74b0e9245243bf47c7896e1f1a3abc18f061505be0b78c791ae518f66408d3502fa33620efc1df239d10ce0188f730ead02b62ea80ad18b503a60748432840b0244102421183ce028a05bc0b703aa08420c6c18d1fbd0846108863d037505be63c816e988b31140ae8c72988b35340b38c4498f331e460d8ce302d63372640c17102ee33ba2accd3f18b605cc6ba45538aa6156263cc15d02b2346a286c0c70a1a021a63ace2302c634ba638c1ff163d2fa629d90ab0ac92efe07d84cb0f2d16662cc8cc2908f2efc423472385e21c8a0bccbe902f235c262cc5ab18b116662cc83bb077a32f226bc22109ad31060ec8f4e82df34ec0b78cf68ab315641288c40987b30f45044b5585f22d5234ac1230d2931960648c4298b309742174c5585b60b7447343cd879a2a422e5c5a12022172a629c47b0bde097487e8e58989f03f43a94c4d8c5a45aa620c0c9010d30f66658a36986b13e4280856283432aac18c8b35169e2b0c1af81a0986713f427a8aef0ab9306629e90da982f2fd461680e11831305666d8c3d02c234ca5f4cbe902c605846384be99a32059c6194a6394d6298c5374bdd86ca0d842b24b9f95560d2c19f8b9e97b72d5c5f74bcb91ce22544d2803d132d2efe12f825d11b5225e44b89b510be23aa5cec2ed00212d5617689ca95b72b6c58e4b2f8bae20e2300c0470c012b5628986e08533319414c8d2902c23202568c175189d291e122889c92773aac022c93b008a291a55cce3920d23632557cbe91899070e7bd81c294970d0c525480d8a2e20322f8c4830be1067e0e3819e9517146c7aa4a818a663e62488c3bd122113262db84c8806f0d8401b406b839a01aa45ece391b1a057c6a94865990636340ad8d528fbb3584682816118c10a660b281691865075e14c81d68f6b38b45578de88e2338cc71e8df08cb33b443888fb48387076c0e1826300b5135e0f180a2850b40342a640dd8a22145c45140a38f6a06ba033c0671a7e33ec0b88d9080cf03740ac815f1a5d00fe051803f00ce04b48ec81471fda0a14033803f025a427c2a180a31eb6135c8ec81471fda21921abc14503b9019e0518357007e3fb40338b57028e0772033c3570146019a2e8c14512490d5e0518ea309fa16d401f85f306161f2c2ec87dc807f3e0401f428596ae0772033c543117a11d2022c16902ca30e201fc03f008a020c0a48924808b019c1b080a3007e01148474067814611d2022c0c908e900fe7c080a300ce3d6c2a183571502055c22684d7029a150c45e8b57179600fc2e88bef04ca24ec17d82ff050a06046168bdb0cb243840228b3c9503028c7ad80670a8630dc26b80a7150211b46294a81a3b244ac23a426584ca316249dccfb1b2205ec62d48bd86c23ada164cb551881019e03382b5059117466918e3302f631f2164c0a300ce035c2da8f5b0a860a3c2ef81e71f3d09d60e881cb1b39019e0518f5b06ae345c2e18543029a3a9c1648c8f02ae11b45e58e8305f60bfc7448bbf212201145ed85d117d2106c20e844d03022fd449d8657034e191c7178067173a09d441b88bd1a41019e0c08659007e019c5978b3d1696072c6cd45d197b62efc6268a8b0ba209cc10383da9277093c12582888ba32f2c01f8d77189a2a0454582731352072c55c452b86d60052164c15708da05347698ea70616176c62942858232044c64b421f8232047c65d41dd95aa24ec06ecce702ca355a051c0a3043e0514051821f025a0374235841f06ba051c55040dd8146087c0a280dd043e028c80c814708d62a8206ec0a3043e036c09680fd056a087c05185f30b6a2f7422f81dd0c36036c09680fd01ae2b442a185df01ba016c2c9852b0591037606b81e701b9077610f854303ba08bc61a8ac709fd07760518bdd043e036c09680fd0a860ad42f985b50836117c30d80db025a03f406b85df0ba210cc61685951ffa0a1411381dd095a38ba2e8c5b501ae177c2e8901f0ea92f7610f80a301b604b43bd80fc95a3051c733459b8b3635ba164c59505922b32142c28503ce3fe210fcc170106150c10f8bdd00e63f0210fc0a3182e052423580a3182e021479c821f1a12314a10fc0a3182e11ac79c8c53043e089460a8ad106ad305660b80a3010a3ce422f846b17ba46dc6298b670be6) (q (ReplayFast.packedGroup 6 0x83655581d70646003c11441d780d22f0205fc00f017d06fe541800f12d60134025804909062edc57b85d716d22e820dec04b090e1c941af406980d20134024800f0b06163c0de84051e6e0d4a0dec00f00d225ac026804900c6119c2348c33150606f43fc86ff1662165c42241bd9506003c4b5804d0092120c414883f109e104c37f41a1955600d45908bc7169e068454986970696197c42c41bb801e120c05f84ce836b007c68440eb81960d843d640bfa1da434a05bc11b086501a603480b7017e2ac42368483090e052c075892d0e16058c5908b6b15ba12941b340eb956206fa05bc069017e11b424380b716d62b74252825304a21a0c0d48a9d047102fe00780eb017e003c24184cf0296220418540eb80d2003c05b80bf98960c2a05bc46d09fd01a665f814b00d213d427e800f0b22121c05b872521e20a5c2ae8af900d202dc24387250b220a5c00790f1170a031c55583190faa07a409787b7094a2cd427e84f50aba003c0de8ad704ee20844918b1c816f01a427a84fd001e2aac18c8483090e38dc2678af10616052405b8feb20be2d04559820e816f0c2c0078483099e2aac18c8af1013603ac5f6833916822cfc5018821164101a65558069036a02dc0dd81bf16b206ec54980be837f2b1c11741bb801e43241ac84a5090613f426790dd165a1a0c5698f0b154a045c555831916fa2a5c0e38a9907022d1205fc92d15a63c2c8758163104e2df205bc1b5037e051c0348451001e180411580bf152a2c4c57d8ac1161a02dc58740bf925a141c27a822d017e2b4c0c0865711322c940eb882516ca2df40218a99167206ec57e41d7925a13d427e85610a0e08b405f8ad3001e120c2438bfd035a075c56d821b16fa29c4491820d05b21d6a115c601158e2c9c59984f509fa158405f83d31e16086e569800f022e2b6c5be8597107906d6034822b036a13f427a864e836b003c2c184fd0906133c86e8b2d0af60bfc30f821b05f206d2327c55d09ff003c55583190c9e08a61149186845713fc28384f5045a08ac300c00f09fa13d42418563099d15ee569800f15562bbc1ac84a516b22aac18c8a93152e2d2c40f4229801e120c511857a80d3052c0a48483090e08a439286011fd61e343858ab300d11e367f584870e4a2a74569885b156608e6555803516422a6c11c4601890e1c940638ad3001e13f4241809b21ba1e5426781bd21d62a744eb8ab316420d9e555803504732a4c55a422988ee06fc00784fd09ea120c2b184ff060e133c1148feb0472410c23082fc84532aac18c850709ea026c04e822901d60794016836707ea410a2bdc00f090628b227fc00f09fa13d42418563099e0f4c3f58a0887f30b6c1fc448586fe2eaa1a9c3530ff10c8e1dd8bb682c7058c0ec81cd1675058e5b781cb1699003e1918487001e16440b1805b0e4a141c27f8b1f1659058e2428163003243bc1918935001e12145618782890b0c8c2c1857b001e177c0b1836509fe10743cb435f95560c64241835f165d003e0b185db001e2b1c2bd812f0646160c20b841b0c023fb41178145047108be1178484801f0ad40074767805a0fee17f8bee801f0fec19187b3064624d40b181e9025e08bc063876706c2003c016846b00891d9e0b1832303d224d411780c70bb6216c3b38b21152604bc3db8b3f155600d420d8b97005a24ba242caab170a2f1c553886f16690fee0b1846d0f1a0c8c49a84f502c6176c27e855d10b61d9c53d83fb1526058c2ed8aab06322bc401a8483090a105c5ae8b3f172e20840898f81157d1e361918935045e031c0a48163064607a409785830af6106c2338601005a0772107cb2110422b5a106c59100b62c9c5fe820f041a151c56d43238646160c2bd8a9f0bbe058c55580350906121420b8b5d173e2cfc42d8ac516422a4c55a81131fda2bda191c32302c62a7c27a84fd0abe1e341b087fb02ad0c8e0b1846d0f1908ae191822a8f1b2a7c2c1857b0bbe1e3415a88428f1b0f4c27e84f50ac61e344fd4a9f8f9a058a497c11902262afa440cac70455208655580351526046455a46978232047c564406995562c845d58b3515ae2c0c5b981d100d21a5a115c50709ea08ac555831916c11e36555888116691296875892e87f708bc65e8aaa841f2aac54f8b2b041e2e02191c48703ca06a205fca93162e02fc5864163a1c60c8c0b1812b056a43fa0b1c3fb02ae058c2c1857b0bba2ac427a83230a0e319411482b50f190fee0b18583090615ec23485dd094a07b4778839716d60fec0168353031e1fe655587f906422082191c5830af617840b183230256160c241857b0bba12940f68ef1072e1ebc016804704712b765cc8aaa82c7160c2bd85e115d6058c525c14708f1058e5848aeb056a058a0e7cb1915ba292c58a4163958e2b4c241848717fa2a9408b905f104e2df458381cf05fe2b7c0b1815915fd2b7e56f81c715c12df65558035156a2d6658b838115292c26575814b08f12c1e58381c716112a6e59a81c7169d073e5558035156a073c54d838116b12bae5758cbe964b2aac5be8381153d2bae23c81490647170c5558323176d045e5758116925b2c944968b1895a72aac1a3834917492a765698a9c997f2aac5d58381154d32f65838b13152a21bc58e4b258246048458741179632045c56e48278086010457041cf839e) (ReplayFast.packedGroup 6 0xeae027840b066f11842de8f5b08ee19341d5835520f6372c19b440b809e11fc264840a89db114c75944c9879e450c75943cf9d66115c1e7440b809e11fc20544b988ae3df223fc2fb1faa0c1c7c98c8f17dd10fe22b89d288670e7c2f689970866250c52688e8886744bc472825b127d102e4c7894d0f3e274a18ec8f5138a227a027c451089a013c18e89f686e3114422689f6863b013c22689f3063a013c22684410c26254218ec04f089a27e20d0c2f108b23ee4099836b0ad610fa0bac5a71f95013e2288441009e06840ba41ab88b206ac11f41a183420dac18e83711392255423f913c86e30dac18e853105f211647c485ad12b10c764d5896302663af20d0c4590341091e099825d05b217fc00a873709de3eba0bac04f08a205d451e89d102662634715913c82eb110428f836b13c20e7c7598453102205d473a4243856a300c3e585e301f61e920d5c62f0e9e3efa0d0c1a11cd105d6098815f0e7e019c6c486bb1e162444654404f889a114422081ab02ea0dc4027824312aa282422c839f047e39542b0893684871164205404f809e28d4856895504862822027c45906d614c479e831d21a206843078963101e204c51c874b054a096c17b8b370dda32ac14e85e7053e045c21f8351039a12bc07f81590262013c7638803048e3a3a1b8c37108b208fc205862f12aa1d3c77b440b847e0684317874f08650dc6868845913d2183c1b886e314690dc61b581a105f2394421f9119116905d622889e106e2114c23b89e11426468c0af81751cc6316a1b8ceb3142506ae228857b03560dc422c839f047e102c4aa856111990bd617a8f8888170684298823f0c5e1d3c73f895886e306ac22c845113b606844ef431d88b2242c0d0890c83571104228857b063a27841b88a0d120216e41e5840b08a611dc3268a1307560d5475b87fb073201bc0d58f2b04cd102e276851506d6170c11f86e70dca1aec3648a0106422ea41da8dd114660e1c0cc84b9023a0e443fa906686e31104228844d0af60c744f085b90d3215c4480837108ee165415c83ab06aa3adc5098a0d06d614cc454824503e2271416e873f16a61c121b8c44108a608fc317874111522714509431d88a2113434c857b0a8a160c22085d708ee0e342c79079073e08fc372831d12aa294464c8a76863b08fc37286c90f921b9c35d836b073e14543998387063a0c843008a7309920b942cb897f04b62cdc2d9877f06e22ebc58d840b016a468473746018dca29344bf458f922e115c2c745d7889a11922cbceb314a9151651e890f12ca28642a2825b074216cc3728ed71455160e228857b0b06113434c844120f216222cacc970615164617988e28b1308fc31787410dce2a8c372839f0b1e16444c68589112116462c889c5176629f22c8c8bf1932228a2c7ceb31279162616e8fdc8b0728f44878a19116e0b747eb457b889a1e7460182b50f9603ec2f187a508ca11da2bac96514620dac38445718a2a148c467456184b63e822afc4591939154e0fb8fb30ae2201a1a9c99506a5073e0e7845714a5153e15889288a1b425402245079276019a282c2ff1cad059e0998e86801f003c0b344ff801e153a1f2c00f07c9049e007812689fb003c28644f5801e154a272c00f182d138e0078b5a810f003c0434291801e0a42252c00f23ad12660078acc811f003c04740e7801e039a140c00f050102260078088890f003c82c4485801e4012241c00f0b110f8e00783e288b7003c2ca44338a6246247f444058a260eda159c7130a990ac615882b30f5d0f4e0fb8e9c879f27944a789d30fc226421bac3750dca2cdc4f5895911fe0c8c50343c5846606dc25787d305390dd67d189de86cf06dc3ee435f98e639fa1a9c2ff0bc50d2e27d85030ab906462dd853f03210ce686e825117d2431a191c25b0ef90c6617b9052839f073c53542a985b22bca121c51f05ee3f1a11cc459185108be22d89e2845b100c5f7422b97120efc3084229a18e09440ff8cad0615086e28f85e9150a299452f8921118e32840cd8fa719fa14dc0f88d9906ea1ba2107c4590341083622c8ad483af114c4f5899d1efe25620e7c9cd14a63dfc4c441bf88061e045f7418b831607f20dec47d096a21d20d6cb57124905fe0b781ad0c7a306c66e417782d618f20b9c1bd02e605dc0b5817f187505ce0de8c451a7605cc62b41bd837a06fc5688d34837f057c0b48c3e837b31146b941bb85e226420aec2e502b9038e07185fc835b057c64040ad812a02b20c6c21d0319068622386e31df60dac2b588f7084d058e2288b82822f169c15440bf89ca138a049c3c5035901a60498c30806b1484121400f806a02fc0df846b00d22aac1c28aa7017e00d4007896b09ea13f402e804d00c60e640de855e80d3163c2c18405001e25ac026804b009201a42418bbd16922e6c1e78498806b045c05f803503ae058c27a84fd0abe03ac1b08797025a200487581a082c70d8455583850ff62a9a08bc1bb017f075c2428aaa806b01a4555803509fa13d4241848708e611e45b58add041a1fbc1ca820f08c2086c7f68aa5022e202c05f855f234e1c2c3f581631e061b6c1b381ce843701a423c820d0fde13f43a980bf1bf1083e03484790a0a11cc5b585830b1e083c5438464841f01a423c850508e62dac2c1858f08ca10040a8857502ad))) (q (q (ReplayFast.packedGroup 6 0x25544f989db14920b1c4cc4039889a0704027841d0836105c2338407088205fc0e781e5046600e4121821b05d208ba10dc21b08ae2862121c9b308ae397476a875e845f097c7f883f9117d00e64a5896f1122115c01c41e59f02075e2208067026208348d587371c8a184c5b88966839f0704027841b083a11340bf8417088225540e789cb146e29447f88232839f07045aa8955009e105c7c0844d08ce115417e877b1a36040c70189af05b2244a0bfc79923a105de7118d7502ca347a0b7c16f02ee05fa0e0c093083a106c23687970f9a159a0dfc459045d06464bb8a6b01be26e2049c02d007a013c0088a29089a114422089c7032206fc049419183ae287a049c04f002211dc229803d138e00b4514844d08a21104049858d200221744fb81cf1e8e25f2049ca290b0e18642fe8bdb060d00b601e804f002200b478b8f5b08d216ec06b8a290be611341ef82fb01c6024c18a8e8d0322098c0ef9101098e0cd40118c2d1821024e0128093090500b601e804f002200b40dfc46918a2161c1ca82b106160794149402d807a004401682fb04c20704183402d809e004423b802d037e22b41ef803d08a628a4220824305ca263c4ee872d12d222244558ffa84870f7c06b85f3089a163418283070b0e0a445ab8242837f11dc2298eb3037d090e574814717ea024c14b41c19faa2fec0a3818d052d06fe008804f007a00b423b844d037e400426441bf87be035c2f9844d0b0e1864182830705222d5c5748147052e063404982cd17e900b6027802d007b013c008803d038228a42268451037e11a462890570b3e21744fb84b90742267447086fa837f28a42268451037e11da0ebc40b147106fe4fb844103ae0bec0df8fd4838300f40278011089a114422090a914521ffc0eb89f6807b013c008803d0a7a28a412188ad0552415c7ad8477087e263c73181c1026609446fc830b095e410c55782d911b2232448442a994521104229846907be07047ea813106d610ac3178741063907060e08fad1cb604cc4d042439452090c1ba846920ae3d6c1e74243889a1104121846920ae1322121c3df0486220c44b856112e2217c44542438a7a0bec1668f17060e0c1427d825300ea13542ae403d809e00442268441215211a464d82e52152114c51487ff0af60f7c25784c50a3e00f41d581c114f22f2a01ec03d076a08fc7ee88a30dca0b6c219403d908e225c1fc82a8802311440088a130022114401e89de845316b429c82f4807b11442268011007a08a44bb918b131108a646589f6807b013c016804f00221134228803d12ee116411f86eb1e2208a44a485710ae626042d4917c845323847d9403d809e00f42b884770a72114c2d682f4807b00441b8402d848615d423b4011807a278401e895b05de013c22684510882004401e8229142200b41ba822b872a0ac4394830b03cb03ec3cb402d8b4e11342288441078a094463890c7061605240a58083013a07941518075005a077423483390aca08ac25784531dba173a1e2c6991152240428f836b073e0b744e28fdd002a1cf40af8b111a2108a6508836b0a3e0f144a582470266238c00a82db045222421e2c0df133d0dd6276847684531a64346854f0a7611dc229822885df113401e89f885cf1164681403d8022110401e82e707fe232c4ab42e785f21134220851f13ea17ec39b8e4518f108a6542852706d6147c11f82290dce12bc2ae85030a5a33c438281f71385070662a889505b221f201ec4f112990046027844d088200f40e08f1d23920042154c8a3055221fa008c2330a3e211c1d5889705de00441fc887e846725e44638f951375086e4d690d70435070601e804f05fa0704393847683831134228844108d20702114c23f076a1b9c539919712fd086e4d6872d116d070617e84f722de1dec0e08f9d20e2131429a85b70afa0adc2b28ea9004200945fa8d0906e90706229869903823acc17c821b0e5a0f144cb421b878a22ba0e0cae30a3e3f74173403d809e1134220857108ee15cc01e81c10aea11942dc822908fa2304172857b095e2754229821b0a7208cc3a685e50c2e16b44b9423395463c34119421b9242086c16e88c6846733fc4b8823314ad15ee50e87a08aeb0ad460187cb177e1e822b9d071098a16dc2b282ff08f915c63938397072a0d4c3ab403d88a63acc2348453009e11342208465151a16e4114847d05ca00f223ec307060a094c12a82b90f86321c2bf834b1cad00f601e89d9078b14e41b5847d0bca1d343a587491e1a2cdc771876f1c920f14444403d946228ac487803d116d08a6638814904510f162b983c48aa7201c39f42e7935a25942a982e703ee345415a830b048215d22a9c9651082243a1bac0890299013e1ba804f06e10eae4d18b9d1209013e1ba804f089a27ca027c375009e0cdc22684410756154a2b0c0df1f2a23122a9c44d13aa11fc264cc9113250eae28985e9138e27541d589511326210447c43ab85f6411418283071e2e140c151850504b225444f189f1073a0bcc8504375809e0eac2288a0b066e1324226845108820dd225cc45713d50dd61ba847f10ba115c11f86eb1e221b9436986e70a2a073c8df85330aa625221bac39f06ea25644f584b913390dd64e382fb1faa3c5c761813108a60dd2264c45113bd102e4b185a7142e0e8423f8ffb1355) (ReplayFast.packedGroup 6 0x1b444fb81330765090e0fb809308f201a41218a0f002601a40fb809308f2090c0aa827581be277a121c6ab236e08164348eb6835b01a40fb82ff08be42cc18a81ad141609541298205025a113436a420588be1ebc10541ad83ee117c18a85431c0a00fa034c069035a08142a181f71c0a075a102c20516ae090a034c1ad0532081417d801302aa06b413a829905620b942208f0b01fe097c1fc8fb10d0e0a840ba8a0904a2457403442b185b20b6c150c87704a232bc50442059e16457c102429984ea004c17d8b570532166c16c88fa853309442cd85f905b20f6a13ac1ad16ae09d430d853d008a38140714275835a2d5c8a080e30487117c02241ad85f606b426489d4844b0c547c08298835b06b412880130266055412f85ef05ca28a45ab822505b20b6c5e4869d10f6228407185b302060e8457a871e844b352c201859a835b004c0aa82e5035906d622b886c835b04cc12f824117921a7c75786f5035a282406f89da835b144c2998ec90a9606c40db84af2202276406f8a0482ab0b340da801303ee05541288a290592114c4a882f514f105560da895502aa004c0fb85f305ca2d5c0d6803f083216f423084151eb61ea411280d7008a08c62428cb2844b144c4ab804517223b3425a90af11b906b60fb8155059a06d400982ff05f60c54049861b0c32118423c82b112ae032c5ab85f3048606b44348927210a301c70c910105b6223484e82a0835b090c5ab80030496032c0d68c130b362fd424c855905b2077c111822504623adc3f9827510aa3b1c19e85d500b10ac60fb809308f20e344aa81b50a26004c12082e501ae14cc2a68713057e235a0aac1b503ee0bfc17d815512aa0ac401c831d86a611e217ac2db110d0b3622f81b503ee0b248ae8e0485930c540eb803f08ea2554065839504a21e5c0968752836b06d43558958836b06d4741895884f70ac422f8314836b25540098959216625444ab895322722532009c2fb127e07dc17f82fb002606d413d82c900720b341588998859b165423c42c980263a0c16642b1882e00fa13dc01303ee093c125867b01260d4c33f41b5802607dc17f815584a20954129867b0126165433f4069880606d2009c1f705f601a413d8013132e16ec7ad8b570bf2117c1648154802709ec17d8b571336124c744825105fe06dc6e487dd054a3c2c00988e484f70bfc17d827b1d12265c15882f4862b024c23942f5836e35846ec815f02d2350c0e08c6085630bec13d8e8905fe07dc03482b108c2075c23c803f13310bbe0db8d4285632e5473182b105933c2c23081d704090ac64cb846108d642744cd82a198262dfc2e38aac84f70bec17f8f5b16ae0ac413d9101239e00945b682a085630ac443490a2856307ac17d8f5b16ae093c883878b2106009408382a1924a117c5fa406985f601a42dd89970b7a18642cf857705fe0b94150825104aa181c44d89cd136207c40db853702060ac433c8b371f9623c4071850685430bec03485bb132e186417f82a1099e0b2420982f513790b2616481c104c90a8603485bd03ee3c2c2018f81054101a60348f0b059a114417742f5896a12c44df42efa36e1eca166c2fb13390a860278150840b100c0a841b5821e06d40a6406985f6266c17d82a1132e01a44ce8f5b08c211448db8869124e107c75b847880d30bec17f82a1132e2d5c12880691339055649282510a7e3d6c2f98bf5040a077c88085570b3a138a034d04f233e01a40aa82a51829055647688eb02aa239a034c20500d217c2150c4931d122d5c1b341f785f60124023804b1e2a07dc4cb83670f4507de17f82fb05ca0b343d38f1504820bbc0fb885301be20120fbc1f704be16c40db8537056219e433b8b370d360a845e4804b008e0bd2177c25f1e2a012c0238e8305de215c2d881b70a6e07dc15886790cee2cdc34d82a117920bd6818816d18910bbe16d82d90b6a170c12f804703ee0bbc2d8884b036e14dc15886790cee2cdc380869b0542126c5e48115095e076415785df0d22035c3239105222605645f342ef8b6a3c5403087930ed6035c4e389291f3e177a166c049008e166a163c09308e1085e2908f190e86085a158c30506160b9473c42a980921a22121c485021d02fe05f835e84673c2c492422f809e11c210dc15302a2020c78584a6837b168c0de408d882a10643cb402d83ae00b420c841508da1e5c2b383eb23a20c2c7fa81ed04c23e9403c808d1e81079616d86ce83af00b42338015186e3e0428341c1991e0c2a0bfc455141900560e0804f082e11340bf8039083a106c236846703ae086c7c0803f0bd217e4220822f002a151451040159f02144c01f84070bd217e40f28a45122e0dac11982430f32162445f817105ba0052121c30b0bb630ac0b28710846714cc289803f04661e6445f82dd138a07c4573855284670c2c2ed882283cb07942d9906d1242096c32e8a5e845f0ad413087cb20e6016c0a381e311be077210dc1d7089a05fc0e0804f082e00fc203896512de25e422b8dd112fd075e0e0804f082e3e04226817f08ce075a0bfc44d0382013c23380392082105c203895502fe286c50a8a3713d23e143e7417f82fe294453481e59d721d7a0bfc17f14821154114417f873a05fa0e7c39d0ebe1f3c36884e71c9505fe29c87ce807311340e0804f082e119c01c8f5b007e)) (q (ReplayFast.packedGroup 6 0x18400bc05f0032005c00d801d0fcd017e02587f70092011c3c2804508a63efc3a4862d00ba0d7c3f8405d80be017400c84511dfe46dc627404b8096011c78a80630fc6071c3d380ad036e05ec6ec406380c63c540258019002e011c3f180ad038e05b43d381030fb2118c17741c78f4e3c543f1804b009206dc68240639e2a1f8c17d87a700c6012c7c64111848a009a030c06100c70bcc3d3406180c200740318e1f0222332417a81c68223044413580611c3e013470e8341008e02b405980491a3e150c078864b0d6a0e4a088c0611c3e150c00e80630c6236e408881c7864a386a088c04b1ba6071c019804d1c3a011c05680491a3e044466482f586fe0e04710814b1819044605981110e75059e223816680c3018417a845321521fdc01c8b7a85eb011c22982f50fe202b402487d706b628a43fb836702f611246954367889a2de21adc05f00c6107c23b42f588a6412c02f806308a211bc8ad8f51083d01861ad80610fee14f43f885250026158a030c35b0fee0184172853d0b6a1f7c28c900121ba1e9c3e0875d04be0bd2030c35b0fee01840318f15002632d21adc35b05ca0d9c3f687d71f9e1d247719175089e08fc3ed436786b60b943f687f11f9e1d343a5874915461bb431687df0b4201340258f6706ce12bc25991cb0fc50d9e28c85c9091a0eec3eb435b86b6412c3f8435b809a299c1ad87490c5a0d7e1af8f670fbd0d7e22487d686b73b843f143398b0e017c02e806100c611947ab814117a2054a19ac153239a055a18ec1f11d7d0bd616d8186859b117c21d84390a02161481342c9873e0dac7a5428784be16b421740bb823e02ec28e42319ace351c0af8dfe83cf07540ec854a835b35d46178d4e817f0e7c2d6825b017d06a611883ef1f01061e0c38f2e8233147c295410d88f211d41f1905c815b31bc62d80ad021a18c462f410d809230e4089804d18f6012c630805f00c200cc0e3811918ee06a40d68c2509020434103864b06b6160463e41ad809230e40a281e68353012c63080ad009230e45e98213090244146124119809631840e38033009230e4089804d18f6000c19f811917a61754109863309020e1444c8c2519062e3c0a38c46823304640d68c248233012c63080491872017c02e806100c606a2056c04b18c2012461c805f00ba01840318287184a02b42ea80bb004e046462f81a98902081c5e84119802e2d9a056c26b009230e41438c2501e2192c32086470062044c0268c7b0096318400e8003168e32241668c5f05ea18cc77e804b18c20724013811918ce013463d801b00c206a4392820717a60b2405690a50bb631fa17ac04d18f6007419f8efd18ed0b36135804918720a1c61280f10c96198c0188113009a31ec0258c6100be018400181c70de616047818bd318fa0cfc7c78c76850f09ac0248c3902260464633804d18f6012c630801d00c60a1c62f82cd035a2f4c109876d067e1282166c5d5035b05140d641e782b2311a08cc04b009200dc3d340ad838a02b40e48c67004e0d8c0658766815b0d0c0e580ad077e408c63b40ad800602b462d8119005e18cc44c8f030c9641dc31c8acf18be001c13581e70132081c0d741c183960a6c315410d84ee03c2013c0271ac5036624f8ffe804f009c5da8ed31801033e0708ef30381009e01380719de60c2a013c0e11a8a056c63180d9196e033c00f8027059a37b4052807100da03146f5834d021a0f2c1f8832512610b361bd81291be2057c6cb8d4485932fe44318bf917e10ac613481391dcd0aa60f8824515010a863a6874b0dea1bb42a4895f0b910a26233809284f7156c23c42258892180a0fbc23f0dca1b245d48277146500e620b85b9007214242be89830bc607dc2b28395072e063a0fbc4170072178c0f485b90a1215f44c182b901261ebc23c4039807228a420b81f7002211e20fbc039082e15c201cc4cb099a12bc20b84f70092011c00e801700ba017c15483a708a60dcc01c846909fe27b411281f704eb111c22487fc83ef129c0bc82cb051100e620b8479088228a425783a70552114c0fb80490b720134200839b098a00e417282751c921b9c3178aa30e9e17944028cff107109d6416882f0ffa34342f24039882e11e425783a70552114c51481f7009216e402684010b260e6c1eb805f00ba006c02384cb099a13145748147051211447b682251cae189428f81ef07d60a5c12082750f5620bc17c85b1007109d622084531c921b9c55187df06f2123c3b1819b0f1108964248815076a20ca0fbc81d106a0ed442641ad809224920aac3bd081d01a62308314807314dc0db8eca806f318414d8c38802701a474181f7002600dc3f4827b141500de17d81f700d2004c2da80391ed6117c280831508ea10dc20e857d006d004e0348e830026055412f81f705f609d40998fb30d3a1a8431782a100722d5c0d6822513a610fc2d9886c844b1114894845304490a8636989df0542101c20b875f13d50a8604981ad1fe227aa13ac1f700d23a0c13a801513ed09d60fb8069035a09d401f841d08361e5c4f94275863a01a20d6c41708c211ca034c1ad171601a4009815504ea283a14cc191143d090e7318924835b090c0d68073186e1aac8d7852904ad06b61218f8116ae01141218407035a01a4009815504be0bec172845310ba16cc0818fe707ba) (ReplayFast.packedGroup 6 0x3cc22382d901de396c724873f026a04dc1d180d28177025c40d890100a201fc0068e770916065c244803304ba081c23d85ed01aa02ec31d83a3074a109421180f306d6097416c80ef058a1cfc0fd80d38d7618a41c3838b0c7e02e404c40bb90360dac77c84210ad602ec22380ef085a1cfc09a81370d760e1c1c5834f0172034c56540d5812e206c480805100fe00341b58ef90916065c244803304ba081c23d85ed08420e8405d863b088e03bc1ec842d0e7e0c3c09a81370d7618a41c3838b0c7e02e456540d38c7e1ab4314830f092e0cc204bcef9227900360cd8ef9012e07e40fd84ef09c2240412e807f040e01440c4881b102e03cc22382d901de1cfc39e8aa30d02124413f82790636046c00680d501a610b2006c00d1761062623d85ed073e0c8422187591fa612ec5d4863b06461be41e885c50d7a1b341c3811d01720bbc20840f3884202ea04bc9010842025c1cf80f30e6e0622079c097073e146c1b5881710360e941d1890104ba11ec2f684211cee1c1c05d844705b21dc42ff82c50e7a04dc340906104fe046c07986450c4e08dc31a40979202097423d85ed0336025c31d419b9202108437887371fa6062605d80ef888e0b6430140979df2167c028847b0bda10841b5851b0e0e125404b913d017703bc51e40978a3617b423d836b0e0e14b44808ef904ba0144257844705b2180c216858b0e7e1cf409a813715461a047e9849104fe09e440d8a310636046c07984a90c8a06c40c4862680ff02ec032839f00a224041b5851b0642110c03f819b10be2ecc25d8ba90e2a1be4017809708a6101c35e86cd070e04740e2838d1e75071618189d110e6097462986f707a228fa03fc0bb00ca110c190851b06d6014448087750ef20714181807f11a9071605d8119913a019408c8e8311a5046606f8890817722a41be8901023228f416e80ba8233066c2218bb30eb21be409886bd0d9a2a2a05dc90103360144223858b10be3e9c40d831f0176005451d84b7005a28da05dcdb51ad6390c8288de3017637d203fc5ff02321cfc39e8aa30d761b247e9838b210204740cc807f069e02e455b41af888a091a0c9c45709b901464f08051073e0ed422186b106d62aec1c684530a86101c117412382a22ff424e405180a22782077c04717260192028c90119fe1be4366876508860e7c08e86df0e7a0ed4358836b15760e341a6840708a602e4017805101de271479d88730d8103be67f87650de23be48678443073e1ac41b58abb069a02e4077405199fe1d943788ef9219e110c1cf86b106d62aec1a680b900a203be56586430d8a0e4a028c5ed08f60e7c1b583210a361d944808443157633fc37886f90d620d343668ef9219e01fc51980ef0332071436f873d071a02e40178207138a06bc1c986bf00a21c1c2968123222e356a091d0231426048c5064051838a081c0d7805103e6189c88b830d064e356a08ec39f08860c84519811d0785048e292855c80bf110c2398475080e0e3402f40479d060df40c9853106be2754023847b0a222e4c09188b308b20dc473f89608247116406ec369096e144423d85312312199c1fb8bc30e9a0d240918aa30dea201c207848f0a923ed40f386db072208243b08b28808f0df41af89d5032614c47418b93144e037445185a108b2183c3a691af1776114427985770c120a84172804714450d7e1be8e8306be3bfc47e836714b6110c05f897a86cf0d7c7418b93032627d423d80dd06fa14c474184430642116411f8ba90dce18bc35d88070e9e1da473f888e86bf0df40c9835f0b4245ea1afc19306be27ba0c9c37317260df474191af0d562eec77f845109e613ec50485770afe182421885a105ca04c44aa837512362964461898504b62ecc37786f114c21a14204819306cd0dd6867862f0e9e31e21b9c37d13aa46bc355850f217e42b4512847b12aa27a473f837183e2245205fc459017d0d7e1be82f906bd0d9e79f81df095232141ac90a306150d7e07a874d154644244ea435ba2d2039c0a843538892275219cc4450bf50c8e73d83c2862b3c2c0a642f59c82054a177c9330dad0b6e326847885a70bc401a42cd8aca11e412a825300c1085e16d81f5042d0a2618580130609006e23085bd0035005e00b8288858f005c16342c9802e0c52117c017045d01a600b8068805b005c0164011802e0042046c017011900f600b803c8127005c049404f802e013a115c0170455075e00b81d6802b005c00a40eb802e03aa154c017234d0a3600b84e48077005c01d4285802e1e1a076c01701d909d600b87ba838f005c26841c1802e0eba0dbc0170f61063e00b87ae82f7005c1694179802e0a320b6c0170f49045600b8790815b005c3cc4079802e19fa030c0170cf5017600b8796809b005c750402b802e00aa025c01700f1012600b818e808f145c154401b85f6188200cc5310509005e00b805d0fe1005e030804b003211a423580ad008e012417c851f002e1e0c3eb84491f8e05e43f683530f95005e056804b02da16ac7b087490d361d2c59b8061022a183400c8469002e013400d87170f820ce425f87a706461f8a0b6c1150fb102b60568115809204540238044822b0064023804908d2117402e87f104ea134a056cb7b0097012c3fb4063889a0b32030c0470092011202fc51b0591007608a81c08033)))) (q (q (ReplayFast.packedGroup 6 0x29620d6c667136e246c0d688c282c711448db8281008e4314355816318ca0bd40ab801f0525058e355845102a2054c064864d02c50a0e09681628503112c8ba8b931d06112c86287210502117409d829302ae1d4c6328282852743fc87782da850730dc0fc42819cca46cc305414f9f9a3fb40a741f783ee32946bd83bd193d09fe4fb8459142509ee1b58389234509e6233804e836b16940da426d84421f920dac25d0369082e4c588d3152227f44e741f7994a0eec1e08ca282fb1174226903b03ea113481d845d0a1a082a0b5c16b18ea36420b5c17d02d633ea0facb910591064e12f82e907421c6c0c983a121f5057e09680ac82331a441574007800e3fca077c8a3134a057c4834065896e254a026cb931dfe01341be805f00ca046407788f3138600345d989bb0de21c84361845308ba26cc1f0894a81df04645c9804d06fa3bfc03281f501de09b452f892b04ba0b5c0fb40ef889e04640268eff04f2017c8d78bbb09f215f421e8131120203bc5004119972601341be8eff023109e602686ab141909b60068921035a26ea132c8a3001a231a03ac9a712160b5c458404d9dfe013422890b4809b004c7418b9308a21aac261830b08c201d43b987530732013403984788113036c04440ef84ba1f1c0fa82d722e5017e1328b931d06114402f826d1165017e132845120ea097474180ef1726017c4518a5b03ea27fc0fbc133214d017e22890750d5603bc5c98e83064209e4462844300be114c6e881f7080e382489f81f884f30c84132845120ea09740fa89ff0e06471437b426584ca03be0778e8313363a0c5c988a7089e09b64ff80b884cb011c741899a846700fc164422b882e0b220d6c2d70171051e2918e4e821b04341158198826f32540b08c22821b06345ee813704c208ac1f58ee50aca035c2fb8147052604bc08682951da63d040254147825a051c20f83e308e9063611981ad04c2016c12a822b031a3b94755809f149508ce12a81ad04560984154850505fe0d2c7cd8365149506b61308293052e0634282415d84660532073c1e9106101de0ae81ac80a303cc2f14005800a0b240d28739044e099413680e71ff20a0c03b805081cf07fc2fb8ee508b6039c20b841b0762014401483f284db176418542658ba60c2a0d2c7cb000904f609e892082ab247c4bb82a514d504f64bc82a514d90456430817e800b0c2c0ff916d0e622fcc11385f71d2e0a0c7728ef504f200142678155027a055c164883b034a0a0408a8c3703ae3aac538826482ab089c5f981ff22da09b474b82831dca001477a85c102aa2f3484883fc82ab09b41138bf3184e07fc8b68e9705063b9400285c10b0a15dc2fb82b1027a0b2441d83e5034a0552002c1db000a0a9a13ccc6d02560aea002c5bf059204bc7e08005095509b65f982fb04d909be785815684db453c7b64259825643fa123cc9313a908de117829908860772117c44706a5077640483cc813f02347f6809f028e119c0ee409f811a3fb4129812d050a027c5f7825104aa310c23a801308ca44d417e409f825a01740468fed04a60a1412a8365069609440a9809f003e03f47d2822f060a0a2417e422f85fe2ba2104c01318b907ee008830883f3013c23c40f381e606620e2c03905720adc0e2818f20ba06620f9cc8f02a5079e2f585ad105639fa0e2c2b9031e0b320cdcbcf17be05845f24199812611e20cbc46d009d0656256905b0951062660c846482bf0bc44d24155862e00aa09bc0110f9504d61d683168243004418582b70572063c008830b0b6a31442b285db002e11e208ec0110616110408e85650bb611e208ec011061603ce15c82b7031d00460088013193500f606887c4806f00dc633401184aa094c01e801080f304e417e401180c2004413d85e2807b094c12a82b501e6018401e807881e70ae4129818e81df456402340d59a02084c5f040d385f20bcc4c540b981aa02e406940d58172344c6a581591add034e769859a819f007c07e40b99ade02e470b865102be033c6a540b98172100c05c8fed1ade352c0ad916518dd02e678583e907ea383c6b780d3198e384c1a18d6f02420f2c05c80171c29034e05a80af149e302a05dc04f08e502e636c8154812f150c0274095801a28aa040cbe117a605845f5407f80c2013c03c40518bc21074056830a801b27844808443073e0c84028807f001a02041e183c703fe2e4c28d836b0bda025c25b85c504da02545518cf11fa6149c1378673151d025e03f8b931426284403f800d12020e7c2218097219e04c477385870afe0c8402880811eb20f0a04ac47b0e7e196c301825b131902060ff8b9308860c8428d836b073e12bc23d85ed0d961b1c3648aa30d7633c477c873d1fa63f442798527219e065404a8131044e3b9c13382590b0e18ec75284a9010212c42d8898681033cd4544400d80fe2e4c00689d10fa224041cf844300fe2e4c00689d1012e433c0988321078e02e435c86bb0dbe1cfc0408fd28173110c545409786421b9c372862f15461b243a08fd3078e020613b8602801b025c39b86c70d6e0144006848b12020664244803304ba01fc103836b01de03cc1cf84431fa228cc08e83c3070e02e413b8351017618cc44c8acb0132020485340bb972621ca04bc051001a122c4808197091200cc03f82071df20dac04b881b0176) (q (ReplayFast.packedGroup 6 0x57200fc01302ee007a03cc5a70bee073405c8215042603540268271061e047c0d1801305ca11641d48fc70dfa03dc0c084410e922f6466b865502a23b8c04186b3026201e41b68b750596100c5b68cd307960cb4668415d81720734026827100f623e206ac04d01720734187811f05fe3c2c06a801f191e0514040821305e6060206acf0b009a02e413880131d4a05dc17e8183191e051415e808104260b7c517819c80f70bfc02d8261043d007e06a815d003e068c684401f809a0734187801305fa0af403d8231003e035449285f703460b2c6598198846302e40a682fb1e16084c11840d580260bf415e830f009a02e40e680c30106029403d82fb04262f8c0a681591e160352187cb57123a068c5bb80af157a004c17e82cb18ca2492165cba71e16065c1658d97090e249a0cbc15109ea065a000c65f113209c41098001013107365ab8c5f066e068c78581cd1722099a0e6cc5f02b635020d1c04d05fe081c1258251043e0af40e6800306120c3c08f80af034602e4194827319623c2c19bc1611a010ca6057811f057a081c05c832785be0c5e3528ff6834702e4019827103a20b7c35386930cc218dc157819d03463ac419e85c3097a060c26c91cf1bb50c3e05c8c5f04e20b7c3538661033a3ac40c191cf18c10c2605c8d5d04e20b7c3538661033a3ac40c191cf1ac10bee13882df0d4e1aa433086411d6202645ff42f3817209c432b88990cbe06740008eb1030602648e78bfe84632f840ac8be2833b09c40e8819c843f004c17e404d85fe087c6048d6705f608c40418c6702b6351c79c82ff1ace087c60480b9191e02146338149015e051465d804d01ee09dc5b38dac8463359c6ff823102d20bca10fc2ff043e0bee6858d67182605646478d46843f0bfc05c8d67016a087c0c0865711320bec1098dad03c6081c051cf0b0145087e10f8f0b14fd0bee56580991a8e01f4179cc8f18cd0afe285850309f613f214bcf0b195101de5f78f3900ed0a466b38d890d2a364a079c5db01e500ae015802c84cf024c3d941779d4a099c17e416b82d605da13dd0cd0eaa31b4814426d88a6147c1cf827a84733cd439789d483cb07941c840bd877202f2116c417066d089e15f874905b213a47838e60839b2d5c0418226800b0014220817b039a08bc19341cd800a111c2218296800b039c1588241000a0c54179801b036e08041878327026216b411c400581ce09040e682b1040201c4002830b09a61dcc75542018436005c0388066839b039c7b182e504823dc40e68453045a14c41008615062a1d2488d862d045e46aa100c24101ce08040e6d0cd034a020c0a281cd0e5108067b88f6305ca43340988453040208b482987491dc618b488d8d39064e3d9c52d422d861e446c51d8eb314d9080688d81f386a6111c4fa41cda19a3bd402240e7914e0066122801881a70bfc0134019804e2d5c2a182070402034c01380e701720bfc4938019124a1c6447e82dd06a500662a182070032009c4938d97002e011200cc20101a6081c00c802701cf039c18241b1810607ca073c5431af2030c3b98b8d0af22fbc06b82908033080417e80b901a6081c28b8543004e249c17f822d02f6039c18a838706fa0c3c19381f10b5a116432c8735003207340d88b8714fe02f2073c2070a86249c116886905ba23f4130805b01ce09b402588df0102032c5ea838309a508b67858d9702a1080e6b48c690c3a056c6cb8d48840304240098110805700ac80041918026042209cc19113a904263a3813902123b4c40141398e8e04e2027c04f0325006e00d847e80570bec0154139845a01da015c3610b0e395c2c383090b7616d42de85850a06142c10182010c460c141838017027200ac1d3810d10d20cec1948316874f07a48ed43618b0e0b3a184c2fb1ed902b604e8b1e800b052463881d704f2013c20c8415015a0012077c0ef06110326064836100910e9613980f685530aa41288752850b04b4142420b86ca04bc025418b804200940c54047808e082a0eec04703b909fe023827e8747011c3c74237808e08da0aac04702a90e860238e7c8737011c1e44191808e06421ccc04714c50e4e023885c8723011c1e6438b808e0f6a181c04706050e260238698870f011c433437d808e21aa1bdc0470f350de6023894886eb011c4bb4373808e25b21b8c04713390da602389ea86cf011c47f435f808e23421a9c047141d0d2e02389cc8693011c4d84331808e23c2193c04714d50c8e02389b88643011c51e431f808e256218dc04713190c560238988861f011c548430d808e281a184c04714a90bd60238a8885df011c50542db808e284a16bc04711a90b3602389f6856f011c53742a7808e24f2150c047123d0a660238a5c852f011c51c4295808e258a149c047142d0a0e023890c8503011c45a423b808e26aa0b9c04713bd05be0b98083062a05ba074c8e511fa23d406f88d68113054c0ab80e9011106b612c81568327398c23c4163a12a11e2077c0470206263206ecead047501d6006892a80bf17b40c9404d9bf637f41de8cba808f11445c98eff009a058c0d6842100be011c35585a1017211e423a833508a60a04063830705ca454403a80dd01dd0a062288b9305061d4a0d6cb9302c60a0402f8eff08a211e423a840708a6011c02686ab035a228c4da89190e46) (ReplayFast.packedGroup 6 0xbbc4e08a0c803b08b4504895501be004e00d899880230b64175400b8f9600043bd400984a60024005801280130004182801d0c1a00441298199005e023441d818d003e00b442885390011007e128801f0f6500be226802e803b0044000801d08a6082401882d510f100c600e8453041200440008031060a4584019c1d7074500c6129808d058e004e009818e803b000400e907f04a2094c046801300ba063c1998479089a00b41c4832105ae0adc17a836b0a460c7411f402f84a21ecc23c801f8362027a00ec01100020424182801d08ca45840eb82da803b0004182825104aa113405382a90f660e5404f81988027000418282510256099a007c0010609002e00080eb060900261c9839914ea0772003c47518ca0cd2001c17b02820cac0e3400196ae00040038b63009a02e400982ff00060024007801d05fa002c0d48b91043a3e2a00ec0071e160b240038001003a005c137401d8442099a007c5f70bea2c8c5a8811f015e056c0b481cb160a2f1407081431e7202145dc8aa9001e00bc56c8fed07ea2c045d1400b825232cc38c800a801f09cc00783a5081a21c2007c0311569002600080070012078c17f80a2801700940d34009809a316c08f8003000e00040f180b9040e093c110891d17a6076c63081cb001231ec5a18c7f1e16309413989a9074a0a2c20681188013013400081db18c2072c1108bd3123a09441038c5b023e02e40048c2504e60a2c348800313520abc1a2833f0b8632243358c7680133c2c003c00103c6013405c82ff0066081c1278221006a002c0b0800f16ae001c48e808116fe076c0ec802f0082307c3ee8037007a2dd40048c7b003a31fc1a890ca803b04b43db4009805e3104251863f0011003e55e8c8f1e59001e01a800b02c200cc1278507000208841288207009a307c05c801305fe2d5c48e89250102076c3ee8037039600f45ba8053001e31fc63d81cb005e01041a183d5003a18dc003400b8066093c2838035000208841288207009a307c0f180b900260bfc591801f17d62d5c017891d124a316c03e80990c7e1ab43248653106e32a40218d9300a6362402a81050016003c6c183430eee0cbc0e584931d163582007c541043a088c252800f0625015659183cb1e520d6406c8d810949014e1b2815e808701040ec8b3d197236141428d88806b33ec000803304422f8405a8207009a307c5ab8c3900fa026444c8ff680672d5c026805300aa34140e5804319f600cc5f080b5005e307c55a801305fa014c0198be10002078c17f8059006a015c6918d27210a0d446984059808a032c12a8bd507060e3c1958d2a80af01140f1803508d6348a02ac1db0001014e00081db009a014c0e587dd009a014c0e581d91bb62d4400081e30186095c8468551011d014e029804d00022fdc02a829b02b21f746478d4280ab01340008e4304d6014c0f1805700aa095a02bc0ab117501560298033009a015448e88bb00a602e400982e50482221c16e831b02c205947db81f101b9015612a80a680a700cc0268c1f00020bfc00f8b570002013402981cb03b63582029cbeb005e24740298d850082000402680b9007a32a402a8d9300ae0d041a38d831afe0c4477e4057805e0164135902480ab36145f5891d005e000402682ff095e0d3c15680591d8e09ac1c0809f034e35fc43480290649014e020800103c6013405c82ff0196421412b8d9303b200f4654809f1b123b1c1a882ac806b0cf41a6834f0096349c5bf812d042100ce04185d100020bfc26b401f96c62e1a000c04d0172004c17f81a3003e357413881d1006a015402b800117d6016c654803300f233ec0689003170e3a940108d088067007c17f8013009a068c01a805500ae00045f580c700a602e46ae827100662c8c6c48291069a0d0c6c28d83174e0afc27f83e680f3013400f82ff00b6004c0d1803500aa015c0008beb018e0cf459181291722012c0cb81eb1b0a0d3c6c9405b80b6007c17f8013009a068c01a805500ae00045f5814500d7020c492405b803e0bfc009804d034600d402a805700022fac0638053067a02e46ae827100663fb4092804b03d6364c148834507da360a000cd5d03a202e4138821300021a4415582af0b860c2415e813f0d9e0e4201ac01f05fe01e402d828f04c6473c01a8f0b170d00d600f82ff00f2016c13191cf1ac2010c147804d1aba074405c82710066068c44380fb04262fac063803503d605b40258d851fd60d9462d8d890166206201ac01f01720bfc0d1805b04c20a3c6ae888704c6473c6b0901d009a0744138801305ca364c7dd803505563c2c60f4035830a1a3c34886690cbe06e40358537128e0c5401a898a80f3013400f82ff00f20c2415e821e80f3013400f8d5d03a202e413880330026084c5f5807906f6020c62d82fd057a0b8435380a10c6e046c03d407980f202e400f8d5d04262fac04180a118b501e600982fd003e357405c821317d601340e88083000601e40bd80b91aba09c40e8821317d601e46c6844711f101ee14b8c1e80f305240a58d3f016e32a200fc04d0172047c0e68271061e087c15e8327039a0c3c10f82bd009a02e4138811f003e0c5c170401f839a02e40268271061e074403c801f117501e645c804c803f013405c81cd04e201ec00f81410026170c03c8075027901e600f814100f2))) (q (q (ReplayFast.packedGroup 6 0x2cc1b1908f0132053c06284d3228a24941de813b16ea03f400584490721008e257802108ba114c02180231dee290c4ae40238a2a008a021c53100420344257845d08a6145402183690b56183c011c74d0dea008a021cf350e6e39147df8a4302f606ea011c023076d00962698fcd10c900860be844d004a070401080a5018a11d2012c045038200948748f5e80470e3405f40118022008c0b980df063d004601180430046004402a89d30b4a017c4a640558266144c06f8339088a1cdc77c8429129d0046011801b0be6015409981090c0a118405d82e50a7e00dc203810d0022144c7a680e8802305cc1868367073e004202ac023008732344ea4037808a3b4c03340238036266c4fa856913b9007600d805d002e00740a880791fda007400480230486014a011c0b70012017400b807900b200dc0c9866d014e02a404f806f0046026c26a403780f23fb4492801d8212017430c801700f217cc00e81450112003a00ec05d002e00dc00e808100b202ac3a9401d8212017430c85f300fa016400b803708f2016c24c8055185a010c05780910286036c1928bf50e1e035c14681ef02c601ec8458207003a0424172807900fa02dc0ef80e9014602b428f822f0ee2040c09b898f077e09dc6dd40ad872604e41a981b506e1028e6358599014308bc0b9401d80ba00dc03e8c2d002e11e402185f3015e0244084861900b2016c24c80550286036c19280d708a607dc4ea836b016e03a44c7817305b2007203dc05d0be601f400b803708f230b402180af0122390201bc03700ba005c0ab803700ba042430c801700fa17cc03d835a81170024029407b81ae11ac0c8807d00f202d403d8c42806f01f40a280db0116064402e846b00a6033401b800e80bb01e4164805d0012028203ec45f001201f403c82c90143027c20f812f001d026e2dd819480f702dc3b9800e80e32d5c3a280a2805707fc15e8207056200ac13590cd17f60984000868b04f6076c05c802705be1a9c324800f18da01c404187dd16ea08d40788c3880e307fc5fd800104f6069400b91d4805707fc08080ad05620af4103800900f6029c0ed80b9004e01c43ee80b10392092433e86a505c604040db822f03fe02b41588009014200ac04d80a500e2134a080c1b7022e040400d89f8820304640988101022e006c8d189e08233040472980010562111c10041178202144c08b811905ca3c14729813105ee25d422c84470dc1046608c8f051ca604c40f99199041a25d208cc001000a009a08bc2f9020203d4087c7490c5a46ac220817b047104061a9811b036e0474087811d0236046408084b7036e0a62080c4c1096e1684298820708b24624739874b0d022cdc37685cd052a096c17b8fc9053a045c0ba840f02021b741f88665033e09f208ec11b0b42046429881b702aa0a9422c8e730529043e08785e705ee0dd208dc01b05b5046608d88fd036e046208dc8fd036e006c08d82f90b21046e00d82390e6e391407a89008233006c15385a10a620a8422c8e73050504560008710821f14c422c85ca821b035c0d4410581063082081cd251c2237546df848119a903ce5af80f281f73c2c1ab40f782fa2862079d04919d903ae20b80ba80331bd42a68eaf047a19c40f882190e1a00640d980bd16160ddc38240e780320d7a026c0e7148e329c12280df110d000e0268002805700ac00140e181e6000a004c009000503762a18204809f150c02740ad815a000a06cc5430459035608680028177150c05d40d18a8609e2065c11d0005031e0e28002818707ec00140bf8a8607e2028c051000502de0908002816b0624001407f8a8601fa01cc039000502ce2a1864c815f13fc00140ab9bf2000a051cc350005028658f8002813f2f7400140998a861fea047c54314f502362a18926810b150c43440818fde000a03ec7e9000501ee863800280f328a40014063849a000a02ed0a90005016e2aa800280b314f40014057872e000a02ac3950005014e2b28002809b00241834043886a078201ec449074100de0f6820a805b0dbc09a401f86d614e430a87491dc6109c2b7856b028d007628f81668027114c16440118bde06f2001c9db0006255400f8013006e00b2001c2ef089200444aa801f00260074001817f005a0bbc01e81cf080e1194164403d8016246a008c01f12aa040c00e82ef0022075c00790431a1d0046009802d12aa02fc00182ef003e00444db8103073a00740bf82dd11860ac40eb810f15da14e40f3402f85e2089a001c003005d00de8868a08805f00740098b55005e26bc1ce8115005a25542d682ef0bd23f0c3a586d3233a282400588ef1fc226f2017c955002600b400e802f0d0e279c12f85ad02060a7c018c2a3001d00be4aa80df1412002c2268013005a16b400e82ef0c5a00c4017803588063c2c0a8403185de244c16c8224805f097c2f4839d02062bd438e401380362664017813100c6004c4f9402f802627cc08482e505de09d422f8f5b05820b0c45288fb038607f200fc01d13cd004e00e82ef0036004c4d7801f12aa244c06f800b1411004e0098ff112a900b6177802d14d200740bf8eb2805b000c016800b187900b64e5893916aa0bbc16c801d14a21abc4aa401f826606bc16c825d09c2137c16286a321c9007600f801d12a9007e0be89f2801f003c185401d803a) (ReplayFast.packedGroup 6 0x97c7e44011800a0bc415e800300160064298801105a600740178fbf10fe1d2c3a4800f166e18b442388db054616b414f802923550076001845301d606fa008c01905990016002801f0086004400e80030016008c2f182a3004e0c645b88942804f1d2c3a48b370c5a3cd44a089a10f7e0be47e44005803e004400180150009007e008801d003205f44a2822f0c250076001804b036e004c11584531f7e1d2431682388023006400881b70599004e0db80128023000c00580190a620cc4191817d00220d2417c83790092096c3a58b37006100661078459063e08a40b940138086019c05d40058086019c2394003800a14c400c851305f2007c00e824100021d343a480030dea18b42a691ab071a11040d880270026083c01980450041009e00f8001004e006400282f9003a1d2431685310a2609043a686f50a9a46ac04684410f660e0c11c80f902fa2d5c08581050335009e00c800505f200743a4862d0cea007c000800300b1007e0408019000a0be4087801d800a3efc07a845308b200844fa4005803a000c0158001000a02940134005803a17dc00280d70032144c01a83390e6e3be488b8eb32346007c0b88097035233ea01ac01d000600040db802b0222010200ec01d00dd007e79a87371df21cf4364873f0d761124136823e803b007403d807900fa0af400c8513010e01dc299801f009a026c4438217030e16bc6b48c4d00aa074c2b6872b0179007e00e807d057a001429980190026019476c82410101007615e800505d20074023808100ee004c1278e2101a2141c0fa816e803b097c00c800513fa0ba415e80df003a004c8d587371cee2f247d981310116113410d4005803e00d403480050006034c0074035807a00d4015804f00060004088403d806a06dc015804b0032144c2f480b905ba007444380410b4e096c19c8445073e1cf439b8d110cde2cdc77c84eb02ea05c4872403580de007e00c851322ce016a00cc05d073600d40bd82cd08b2012c01580030356145407380f50e961bb43a686f50b42000429885eb05020a54122880d0032007a01ac531012e101c01a804b0056039c00782a3195500d622684410a6200d40d08138806b0d2c191855f047500ce4c990af11f100a6014844102a603fc035402d80fe00bc46c4029826203fc769802908920dc4224802d02fa004401a801300660d9a01ac449013d00ce17683d31e221d4429c8048805b1124221803d01220a1c1ba40298142263c009817d0042114c01488f50a3e0b640798f4c8053017c141823b18b20a4a009c00b0056023c012817d0066110405f817d0066038c89f8013010602644928355028a00b401481788027003c0ab815302c600d2008c011002502960088ca68147004407b409f802203ba026c0110099026e00881e480eb004403a409580220992023c011008d0246008827e811f004411b408b8022091a01ec011007902260088094801b0044006408780222142042c0110605020600891d080ff00444b2407d8022262a03dc0110f7901e600887b880ef004417e4073802226ca038c011122d01be008899e80d300444e7406780221192030c01113f1017e008832080bb004416d405b80222402027c0111109010600888c6807f00444e14037802224aa00ec011116d006e4f08011803a02e4008801b046500d61fd8c6c8023004400d80d70be601a40d480368037042401a801101ae006c2f986190c36181414480170082038c1ad808903261742008c0350c1a006c008805b007e08cc00b804f001e410c11784d280b7036402d8605032201a47628bd7001d016e00d860d0022006c02cc893071500ce019800e80933b3c57283728087003c01dc033025e417401d803320ba022c019804308da11ac06588bc808700cc021804908da11ac0658ea715710126019905d0115010e019812f20ba00ee84f808a8067417401d846d08ce113401f8f81006604540b5403b825e00ec20f835d213e4174550804901c6020c5bf8bd507f6010a024c12f0a5e00ee15a803b01920cd201dc03b0bb2174c82e8c1d0092016484887b480b34174615838506fe30140608c7d175a049c0b0882280770ad4097803a8093106c02440558a66144c1228c4d0565004600882da8027114c01083a280230dc4008803f006a015418f8013059a3b041b44011806a0364008405586d60b32018c0311f9100d622f8020800f001c239401180220dc2014c0290315000e183800300aa00ac125824f00c200d403f405580b2323c001805517dd0166168850309f60b3c1348e530bee01640a6808315d2041c036808680b30b447858f6515d1012e02c804b0176016c172804b02d5016e172804b172205ba02cc2e50005015677a8d97011a0c02025c2e50006012c068802b05ca0c1c007808d03d2021404788df04de1e12025c2e5060a005c15c82e500961dec183803b017e00d406e403b883617642e9803b0669012e06380c2808b01dc05f40438a8e009a020c461007e007201ac0011eda003c2bf8587057205b42ee4025804211742268035004a06dc5f7801d05f90096226800903260084041845d004a01cc61b809f1d56136c025402581963634010845d08d61074012807101ca34ac5ab811300a6424407080271b1a38c46fe8d2b1c5207540208c0e80470084068817b08be117401189e108f2)) (q (ReplayFast.packedGroup 4 0xc01c804300a1000e000800d0012014c02b826b00060b24236800f1076018c3a9800702a63fac07d4003800200340048053002e015c135800f00061d4c095800b019e422a005c017001e09ac005400d801a003c008806d025e04ac0498753000700040014011801e07b413582bb001b0004070800e801706b40a9400581aa0202001c009060e00ac03b40018002001402e4001800a002c0008019011100060088003002a002c00c8005001a1114289807500260b74122804b1bc600047004011801600642108011000a0252005c0030016105c021400b80220014001801b0016005405f817b1cc6021c03b8085003a0ae4101401d8022322c001401b800a0182009c03712a6210401f401180360044002800300160054007801d00e2004c01d904300e6127416c816318d50076001800f0572002c20b80bf0246096477a8157013a0264076835507ae142200dc44900220014051822e80230014008844900350066005800280230f2c00180150026003c01d80bf010e01dc8218e631ae10016008817d00320da4008800f0546001400e802108a60bc400c8fbf0e962cdc12e8fc9063d007600c800300160d9a00cc003002205f402180bf071a0084229800505e2002c0178fbf0e9a1d2c3a486f5166e18b420284af0bc60a8c79a802d1206) (ReplayFast.packedGroup 1 0x400280030012001c01288f905ce235a003c00300b600160038001000900260038001000a000c1b3400780020022001c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25201 : (runProg 6 (evenMask 217) (s25201,get4 s25201 0) p25201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h58 h64 h78 h80 h87 h91 h94 h96 h102 h103 h106 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4567 u106 106) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5742 u39 39) u103 103) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,⟨(R Z3183 u58 58),(R Z7737 u94 94),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u1 Z181 1),(R Z5082 u114 114),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1316,Z5864,Z1316,Z1316⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7031,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3566⟩,⟨⟨(R u15 Z505 15),(R (R Z5372 u39 39) u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z6286,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u117 Z2744 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5501 u91 91),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u38 Z1937 38),(R Z6562 u94 94),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2935 121),(R Z7468 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4270 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4600 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5767 u106 106),Z1114,Z1114⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨(R Z3260 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R (R Z5139 u39 39) u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1367,Z5994,Z1367,Z1367⟩,⟨Z2649,(R Z7076 u80 80),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u4 Z564 4),Z5396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u38 Z1729 38),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u53 Z2762 53),Z7281,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3839⟩,⟨⟨Z888,(R Z5542 u106 106),Z888,Z888⟩,⟨(R u57 Z2095 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),Z7510,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4682 u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z5792,Z1182,Z1182⟩,⟨Z2348,Z6924,Z2348,Z2348⟩,Z3376⟩,⟨⟨(R u68 Z361 68),(R Z5166 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1470,(R Z6110 u80 80),Z1470,Z1470⟩,⟨Z2683,(R Z7132 u94 94),Z2683,Z2683⟩,Z3691⟩,⟨⟨(R u78 Z635 78),(R (R Z5421 u91 91) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1825 4),Z6422,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7319 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3878⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5575 u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2154,(R (R Z6698 u64 64) u128 128),Z2154,Z2154⟩,⟨(R Z3050 u91 91),(R (R Z7563 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩,(R (R Z4380 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4718,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z5828,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2433 112),(R (R Z6970 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3491⟩,⟨⟨(R u65 Z424 65),(R Z5325 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6182,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u53 Z2725 53),Z7184,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩,⟨⟨(R u15 Z710 15),(R (R Z5470 u91 91) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1862 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2908,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2908,Z2908⟩,(R Z4151 u106 106)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2215,(R (R Z6763 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z3101 u128 128),Z7641,(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R (R Z4534 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4578 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R (R Z5747 u39 39) u103 103),Z1077,Z1077⟩,⟨Z2245,(R (R Z6838 u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7744 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z5092 u91 91) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1329,Z5868,Z1329,Z1329⟩,⟨Z2573,(R (R Z7036 u64 64) u128 128),Z2573,Z2573⟩,Z3575⟩,⟨⟨(R Z541 u79 79),(R Z5377 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6298 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u117 Z2750 117),Z7245,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3803⟩,⟨⟨Z833,(R Z5506 u91 91),Z833,Z833⟩,⟨(R u38 Z1948 38),Z6578,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u121 Z2939 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4608,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R Z5777 u106 106) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2318,Z6906,Z2318,Z2318⟩,⟨Z3321,(R (R Z7814 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z5147 u39 39) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1404,(R (R Z6028 u64 64) u128 128),Z1404,Z1404⟩,⟨Z2661,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2661,Z2661⟩,Z3602⟩,⟨⟨(R u68 Z581 68),(R Z5406 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z6358,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,⟨(R u117 Z2788 117),Z7287,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3858⟩,⟨⟨(R Z913 u114 114),(R Z5548 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 Z2123 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z7516,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4688 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1208 u32 32),Z5807,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u38 Z2365 38),(R Z6933 u80 80),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3415⟩,⟨⟨(R u68 Z373 68),(R Z5181 u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2700,(R (R Z7144 u64 64) u128 128),Z2700,Z2700⟩,Z3710⟩,⟨⟨(R u78 Z687 78),(R Z5429 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1833 4),Z6434,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2880 u64 64),(R Z7353 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3882⟩,⟨⟨(R u4 Z976 4),Z5582,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2162 u58 58),(R (R Z6712 u64 64) u128 128),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩,Z4402⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4722,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1280 121),Z5834,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2482 112),(R Z6992 u94 94),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3498⟩,⟨⟨(R u65 Z431 65),Z5331,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1565 15),Z6206,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2729 53),(R Z7189 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩,⟨⟨(R u15 Z714 15),(R Z5476 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1871,Z6510,Z1871,Z1871⟩,⟨(R u57 Z2920 57),(R (R Z7444 u80 80) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4170⟩,⟨⟨(R u68 Z1013 68),(R (R Z5722 u39 39) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2222,(R Z6790 u80 80),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4542 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4582 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,(R (R Z5751 u39 39) u103 103),Z1090,Z1090⟩,⟨(R Z2267 u48 48),(R (R Z6873 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7759 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z5101 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1336 u94 94),Z5872,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2585 u58 58),Z7042,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3582⟩,⟨⟨(R u4 Z548 4),Z5382,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R (R Z6309 u80 80) u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2754 53),(R Z7254 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3826⟩,⟨⟨(R u65 Z851 65),(R (R Z5533 u39 39) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z2046 38),Z6622,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u121 Z2943 121),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4634,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5782 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2325,Z6910,Z2325,Z2325⟩,⟨Z3341,(R (R Z7839 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z340 4),(R Z5153 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),(R Z6042 u80 80),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2667,(R (R Z7094 u64 64) u128 128),Z2667,Z2667⟩,Z3637⟩,⟨⟨Z599,Z5410,Z599,Z599⟩,⟨(R Z1790 u39 39),Z6378,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2808 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3862⟩,⟨⟨Z917,Z5557,Z917,Z917⟩,⟨(R Z2131 u106 106),Z6678,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3014 57),(R Z7523 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4698,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1223 96),Z5813,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6938 u80 80),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3422⟩,⟨⟨(R u1 Z389 1),Z5190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),Z6146,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2714 u114 114),(R (R Z7157 u64 64) u128 128),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3718⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R Z5456 u39 39) u91 91) u103 103),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u4 Z1838 4),(R (R Z6448 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2892,(R (R Z7387 u64 64) u128 128),Z2892,Z2892⟩,Z3886⟩,⟨⟨(R u4 Z984 4),Z5586,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2195,Z6725,Z2195,Z2195⟩,⟨Z3086,Z7597,Z3086,Z3086⟩,Z4414⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4730,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,(R Z5855 u114 114),Z1299,Z1299⟩,⟨(R u112 (R Z2502 u80 80) 112),Z7005,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3531⟩,⟨⟨(R Z461 u14 14),Z5338,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u15 Z1569 15),Z6222,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2736 53),(R Z7194 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3775⟩,⟨⟨(R u15 Z718 15),(R (R Z5482 u91 91) u114 114),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 Z1917 117),(R (R Z6529 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2927 57),(R Z7457 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4182⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5727 u39 39) u103 103),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2228,(R Z6796 u94 94),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7686 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R (R Z4548 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4586 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z5760 u106 106),Z1099,Z1099⟩,⟨(R u112 Z2275 112),Z6884,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3256,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R Z249 u14 14),(R Z5109 u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1340 u94 94),Z5978,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2623,(R Z7053 u80 80),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R u4 Z557 4),(R Z5391 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R Z6330 u80 80),Z1712,Z1712⟩,⟨(R u53 Z2758 53),Z7261,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3830⟩,⟨⟨Z879,(R (R Z5538 u39 39) u103 103),Z879,Z879⟩,⟨(R (R Z2079 u102 102) u103 103),Z6634,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2976 121),Z7495,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4676 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u23 Z1151 23),(R Z5786 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2344,(R (R Z6916 u64 64) u128 128),Z2344,Z2344⟩,⟨Z3355,(R (R Z7850 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z347 4),Z5157,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R (R Z6097 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2678,Z7122,Z2678,Z2678⟩,Z3674⟩,⟨⟨(R u78 Z631 78),Z5414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7303 u80 80),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3874⟩,⟨⟨Z941,Z5564,Z941,Z941⟩,⟨Z2145,(R (R Z6688 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u121 Z3028 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4706,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z5824 u114 114),Z1235,Z1235⟩,⟨(R u15 Z2417 15),(R Z6944 u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3471⟩,⟨⟨(R u65 Z415 65),(R (R Z5317 u91 91) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R (R Z6168 u64 64) u128 128),Z1507,Z1507⟩,⟨(R Z2718 u114 114),(R Z7173 u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3727⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5462 u39 39) u91 91) u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1854 68),Z6470,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2901,(R (R Z7397 u64 64) u128 128),Z2901,Z2901⟩,Z4134⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5712 u39 39) u103 103) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2206,(R (R Z6747 u64 64) u128 128),Z2206,Z2206⟩,⟨Z3094,(R (R Z7631 u64 64) u128 128),Z3094,Z3094⟩,(R (R Z4520 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5074,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1310 u58 58),(R Z5860 u114 114),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7020,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3539⟩,⟨⟨(R u78 Z472 78),(R (R Z5365 u39 39) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z6232 u64 64) u128 128),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨(R u117 Z2740 117),(R Z7200 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩,⟨⟨(R u15 Z722 15),(R Z5487 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u38 Z1929 38),(R Z6538 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2931 121),(R Z7462 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4187⟩,⟨⟨(R u53 Z1041 53),(R (R Z5731 u39 39) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2235,(R Z6808 u94 94),Z2235,Z2235⟩,⟨Z3158,(R (R Z7711 u64 64) u128 128),Z3158,Z3158⟩,(R Z4556 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4570 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),(R (R Z5743 u39 39) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2240,Z6827,Z2240,Z2240⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7738 u94 94),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z5085,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,Z5865,Z1317,Z1317⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7033 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u15 Z512 15),(R Z5373 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z6290 u64 64) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u117 Z2745 117),Z7218,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩,⟨⟨Z811,(R Z5502 u91 91),Z811,Z811⟩,⟨(R u38 Z1939 38),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2936 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4272 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R (R Z5774 u106 106) u114 114),Z1115,Z1115⟩,⟨Z2296,Z6897,Z2296,Z2296⟩,⟨(R Z3261 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z5142 u39 39) u103 103) u114 114),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1394,Z6000,Z1394,Z1394⟩,⟨Z2658,(R Z7077 u80 80),Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u4 Z566 4),(R Z5403 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1736,(R (R (R Z6348 u64 64) u80 80) u128 128),Z1736,Z1736⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7282 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3840⟩,⟨⟨Z890,(R Z5543 u106 106),Z890,Z890⟩,⟨(R u57 Z2100 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3001 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4683 u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u23 Z1185 23),Z5794,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u38 Z2353 38),Z6928,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3380⟩,⟨⟨(R u68 Z366 68),Z5168,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,Z6114,Z1471,Z1471⟩,⟨Z2689,(R Z7133 u94 94),Z2689,Z2689⟩,Z3692⟩,⟨⟨(R Z651 u79 79),(R Z5422 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1827 4),Z6424,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2859,(R (R Z7331 u64 64) u128 128),Z2859,Z2859⟩,Z3879⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5576 u114 114),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2157 u58 58),(R (R Z6705 u64 64) u128 128),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3052,Z7567,Z3052,Z3052⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4719,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z5830,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2439,(R (R Z6981 u64 64) u128 128),Z2439,Z2439⟩,Z3493⟩,⟨⟨(R u65 Z427 65),(R Z5326 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6184,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u53 Z2726 53),Z7185,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩,⟨⟨(R u15 Z711 15),(R (R Z5471 u91 91) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1863 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2909 u128 128),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4152 u106 106)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5717 u39 39) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2216,(R (R Z6778 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z3103 u128 128),(R Z7648 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R (R Z4536 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4579 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5748 u39 39) u103 103),Z1082,Z1082⟩,⟨Z2246,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2246,Z2246⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7746 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z5094 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,Z5869,Z1330,Z1330⟩,⟨Z2576,Z7037,Z2576,Z2576⟩,Z3577⟩,⟨⟨(R Z543 u91 91),(R Z5378 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z6301 u80 80),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u117 Z2751 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R Z5507 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1949 38),(R (R Z6597 u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2940 121),(R Z7483 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z5778 u106 106) u114 114),Z1125,Z1125⟩,⟨Z2319,(R Z6907 u94 94),Z2319,Z2319⟩,⟨Z3323,(R (R Z7816 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z334,(R Z5148 u106 106),Z334,Z334⟩,⟨(R Z1415 u32 32),Z6034,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2662,Z7087,Z2662,Z2662⟩,Z3613⟩,⟨⟨(R u68 Z586 68),(R Z5407 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R Z6362 u94 94),Z1765,Z1765⟩,⟨(R (R Z2805 u102 102) u114 114),(R (R Z7289 u64 64) u128 128),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3859⟩,⟨⟨(R Z914 u114 114),(R Z5549 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 Z2125 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7520,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4690 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1219 96),Z5809,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u112 Z2377 112),(R Z6935 u80 80),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3417⟩,⟨⟨(R u68 Z379 68),(R Z5182 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1487,(R Z6130 u94 94),Z1487,Z1487⟩,⟨Z2709,Z7145,Z2709,Z2709⟩,Z3712⟩,⟨⟨(R u78 Z696 78),(R Z5430 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1834 4),Z6440,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3883⟩,⟨⟨(R u4 Z978 4),Z5583,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2189,(R Z6716 u80 80),Z2189,Z2189⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7588 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩,Z4404⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4723,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1288,Z5835,Z1288,Z1288⟩,⟨(R u112 Z2485 112),(R Z6997 u94 94),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩,⟨⟨Z436,Z5332,Z436,Z436⟩,⟨Z1566,Z6214,Z1566,Z1566⟩,⟨(R u53 Z2731 53),(R Z7191 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3741⟩,⟨⟨(R u15 Z715 15),(R Z5477 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6514,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u57 Z2921 57),(R (R Z7449 u80 80) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4172⟩,⟨⟨(R u68 Z1015 68),(R (R Z5723 u39 39) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2223,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7677 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4543 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4583 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R Z5752 u39 39) u103 103),Z1093,Z1093⟩,⟨(R Z2268 u48 48),(R (R Z6877 u64 64) u128 128),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3234 u64 64),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z5104 u39 39) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1337 u94 94),Z5954,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2613,Z7047,Z2613,Z2613⟩,Z3583⟩,⟨⟨(R u4 Z551 4),Z5386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1698 65),(R (R Z6310 u80 80) u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2755 53),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3827⟩,⟨⟨Z859,(R (R Z5534 u39 39) u103 103),Z859,Z859⟩,⟨(R (R Z2055 u39 39) u48 48),(R (R Z6626 u64 64) u128 128),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2944 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4644,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u23 Z1134 23),(R Z5783 u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2334,Z6913,Z2334,Z2334⟩,⟨Z3351,(R (R Z7841 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z341 4),(R Z5154 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),Z6050,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2668,Z7098,Z2668,Z2668⟩,Z3642⟩,⟨⟨(R u15 Z615 15),Z5411,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7296 u80 80),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3866⟩,⟨⟨(R u23 Z922 23),Z5558,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z2137,Z6682,Z2137,Z2137⟩,⟨(R u57 Z3015 57),(R Z7525 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4700,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1226 96),Z5814,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2401,(R Z6940 u80 80),Z2401,Z2401⟩,Z3425⟩,⟨⟨(R u1 Z392 1),Z5191,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),Z6150,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2715 u114 114),(R (R Z7162 u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3719⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R (R Z5458 u39 39) u91 91) u103 103) u114 114),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u68 Z1848 68),(R Z6453 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2895,(R (R Z7394 u64 64) u128 128),Z2895,Z2895⟩,(R Z3915 u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5708 u39 39) u103 103) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2196,(R (R Z6730 u64 64) u128 128),Z2196,Z2196⟩,⟨Z3088,(R (R Z7604 u64 64) u128 128),Z3088,Z3088⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4731,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,(R Z5856 u114 114),Z1300,Z1300⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7006,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3534⟩,⟨⟨(R Z462 u14 14),Z5339,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z6226,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u117 Z2737 117),(R Z7197 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩,⟨⟨(R u15 Z719 15),(R Z5483 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z6530 u64 64) u128 128),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z2928 57),(R Z7458 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4184⟩,⟨⟨(R u53 Z1030 53),(R (R Z5728 u39 39) u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2230,Z6798,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7691 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z4550 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4587 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z5764 u106 106),Z1101,Z1101⟩,⟨(R u112 Z2285 112),Z6885,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3257,(R (R Z7775 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z262 78),Z5113,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1349,Z5982,Z1349,Z1349⟩,⟨Z2635,(R Z7069 u80 80),Z2635,Z2635⟩,Z3591⟩,⟨⟨(R u4 Z560 4),Z5393,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u38 Z1718 38),(R Z6337 u80 80),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7262,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3833⟩,⟨⟨Z882,(R (R Z5539 u39 39) u103 103),Z882,Z882⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z7499,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4307⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4678 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u23 Z1153 23),(R Z5787 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2345,(R Z6917 u80 80),Z2345,Z2345⟩,⟨Z3357,(R (R Z7851 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z351 4),(R Z5159 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1444 u91 91),(R (R Z6098 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2679,(R (R Z7127 u64 64) u128 128),Z2679,Z2679⟩,Z3675⟩,⟨⟨(R u78 Z632 78),Z5416,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1816 u103 103),Z6406,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2833 117),(R Z7304 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3875⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5565,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2147,Z6690,Z2147,Z2147⟩,⟨(R u121 Z3036 121),Z7542,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4708,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1239 57),(R Z5825 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u15 Z2420 15),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3477⟩,⟨⟨(R u65 Z418 65),(R Z5319 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,Z6170,Z1509,Z1509⟩,⟨(R u53 Z2721 53),Z7177,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5463 u39 39) u91 91) u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1857 68),Z6477,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2904,(R Z7403 u80 80),Z2904,Z2904⟩,Z4135⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2207,(R Z6749 u80 80),Z2207,Z2207⟩,⟨Z3098,(R (R Z7632 u64 64) u128 128),Z3098,Z3098⟩,(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨Z175,(R (R Z5077 u39 39) u103 103),Z175,Z175⟩,⟨(R Z1311 u58 58),(R Z5861 u114 114),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u78 Z478 78),(R (R Z5369 u39 39) u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1583 96),(R Z6234 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u117 Z2741 117),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3783⟩,⟨⟨(R u15 Z723 15),(R (R Z5496 u91 91) u114 114),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u38 Z1931 38),(R Z6542 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2932 121),(R Z7463 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4188⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z5739 u39 39) u103 103) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2236,Z6809,Z2236,Z2236⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z7726 u64 64) u128 128),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩,(R Z4558 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4572 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1070 u87 87),(R (R Z5744 u39 39) u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2241,(R (R Z6828 u64 64) u128 128),Z2241,Z2241⟩,⟨(R Z3205 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z5087,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7034,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3572⟩,⟨⟨Z517,(R Z5374 u106 106),Z517,Z517⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z6292 u64 64) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u117 Z2747 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R Z5504 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1942 38),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u121 Z2937 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5775 u106 106) u114 114),Z1118,Z1118⟩,⟨Z2308,(R (R Z6900 u64 64) u128 128),Z2308,Z2308⟩,⟨Z3263,Z7801,Z3263,Z3263⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z5144 u39 39) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1398,Z6006,Z1398,Z1398⟩,⟨Z2659,(R Z7078 u80 80),Z2659,Z2659⟩,Z3599⟩,⟨⟨(R u68 Z574 68),(R Z5404 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6350,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2781 117),Z7283,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3841⟩,⟨⟨Z895,(R (R Z5545 u106 106) u114 114),Z895,Z895⟩,⟨(R u57 Z2102 57),Z6654,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3002 57),(R Z7512 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R (R Z4326 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4684 u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1186 23),Z5795,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2354,Z6929,Z2354,Z2354⟩,Z3412⟩,⟨⟨(R u68 Z367 68),Z5169,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1472,Z6118,Z1472,Z1472⟩,⟨Z2697,(R Z7135 u94 94),Z2697,Z2697⟩,Z3696⟩,⟨⟨(R u78 Z683 78),(R Z5423 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1828 4),Z6426,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2865,(R (R Z7342 u64 64) u128 128),Z2865,Z2865⟩,Z3880⟩,⟨⟨Z970,Z5577,Z970,Z970⟩,⟨(R Z2159 u58 58),(R (R Z6708 u64 64) u128 128),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3060,Z7576,Z3060,Z3060⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4720,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),Z5831,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6989,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3495⟩,⟨⟨(R u65 Z428 65),(R (R Z5329 u39 39) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,⟨(R u53 Z2727 53),Z7186,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3737⟩,⟨⟨(R u15 Z712 15),(R (R Z5472 u91 91) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1864 68),(R Z6494 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2910 u128 128),(R Z7441 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5720 u39 39) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2217,(R Z6784 u80 80),Z2217,Z2217⟩,⟨(R Z3104 u128 128),(R Z7650 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R (R Z4538 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4580 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,(R (R Z5749 u39 39) u103 103),Z1087,Z1087⟩,⟨Z2256,(R (R Z6855 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3211,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z213 65),(R Z5097 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1334,Z5870,Z1334,Z1334⟩,⟨(R Z2581 u58 58),(R Z7038 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3579⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5380 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1659,(R Z6302 u80 80),Z1659,Z1659⟩,⟨(R u117 Z2752 117),(R Z7248 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3809⟩,⟨⟨(R u65 Z843 65),(R Z5508 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,(R (R Z6600 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z4628 u114 114),Z35,Z35⟩,⟨(R Z1126 u94 94),(R Z5779 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2320,Z6908,Z2320,Z2320⟩,⟨Z3331,(R (R Z7817 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5151 u106 106) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),Z6036,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2665,Z7089,Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u68 Z587 68),Z5408,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1787 u39 39),Z6370,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2806,Z7290,Z2806,Z2806⟩,Z3860⟩,⟨⟨(R Z915 u114 114),(R Z5550 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2126 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4692 u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1221,Z5811,Z1221,Z1221⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R Z6936 u80 80) u94 94),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3418⟩,⟨⟨(R Z384 u80 80),Z5186,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1495 u94 94),Z6140,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2710,Z7150,Z2710,Z2710⟩,Z3713⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u4 Z1836 4),Z6442,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2883 u64 64),Z7367,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3884⟩,⟨⟨(R u4 Z980 4),Z5584,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2191,Z6718,Z2191,Z2191⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7589 u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩,Z4406⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4726,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1294,Z5836,Z1294,Z1294⟩,⟨(R u112 Z2491 112),(R Z6998 u94 94),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3527⟩,⟨⟨Z440,(R Z5334 u114 114),Z440,Z440⟩,⟨(R u23 (R u15 Z1567 15) 23),Z6217,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u53 Z2732 53),(R (R Z7192 u80 80) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩,⟨⟨(R u15 Z716 15),(R Z5479 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u53 Z1888 53),Z6517,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2922 57),(R (R Z7450 u80 80) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4174⟩,⟨⟨(R u68 Z1016 68),(R (R Z5724 u39 39) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2224,Z6793,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7681 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4544 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4584 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1094,(R Z5757 u106 106),Z1094,Z1094⟩,⟨(R u112 Z2273 112),(R (R Z6880 u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u64 64),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z228,(R Z5105 u106 106),Z228,Z228⟩,⟨Z1338,(R Z5970 u80 80),Z1338,Z1338⟩,⟨Z2618,Z7049,Z2618,Z2618⟩,Z3585⟩,⟨⟨(R u4 Z554 4),Z5388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1700 65),(R Z6322 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7258,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3828⟩,⟨⟨Z864,(R (R (R Z5536 u39 39) u103 103) u114 114),Z864,Z864⟩,⟨(R u112 Z2073 112),(R (R Z6628 u64 64) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2945 121),(R Z7491 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4648,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z1135 23),(R Z5784 u106 106),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2336,Z6914,Z2336,Z2336⟩,⟨Z3352,(R (R Z7842 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z345 4),(R Z5155 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1433 96),Z6076,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2671,Z7099,Z2671,Z2671⟩,Z3645⟩,⟨⟨Z618,Z5412,Z618,Z618⟩,⟨(R Z1813 u103 103),(R (R Z6398 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2817 53),(R Z7298 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩,⟨⟨Z926,(R Z5560 u114 114),Z926,Z926⟩,⟨Z2138,(R (R Z6685 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u121 Z3026 121),(R Z7527 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4702,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1228 96),Z5816,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2413,(R Z6942 u80 80),Z2413,Z2413⟩,Z3469⟩,⟨⟨(R u1 Z396 1),Z5192,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1499,Z6162,Z1499,Z1499⟩,⟨(R Z2716 u114 114),Z7163,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3724⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z5460 u39 39) u91 91) u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u68 Z1851 68),(R Z6454 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2897,Z7395,Z2897,Z2897⟩,Z4126⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2198,Z6736,Z2198,Z2198⟩,⟨Z3092,Z7623,Z3092,Z3092⟩,Z4420⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4732,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,(R Z5858 u114 114),Z1302,Z1302⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7008 u64 64) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3536⟩,⟨⟨Z464,(R (R (R Z5363 u39 39) u103 103) u106 106),Z464,Z464⟩,⟨(R u23 Z1571 23),(R (R Z6229 u64 64) u128 128),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u117 Z2738 117),(R Z7198 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩,⟨⟨(R u15 Z720 15),(R Z5485 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u38 Z1925 38),(R (R Z6532 u64 64) u128 128),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u57 Z2929 57) u58 58),(R (R (R Z7460 u64 64) u80 80) u128 128),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩,Z4185⟩,⟨⟨(R u53 Z1032 53),(R (R Z5729 u39 39) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2233,Z6800,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7693 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4551 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4588 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z5765 u106 106),Z1103,Z1103⟩,⟨(R u112 Z2287 112),(R Z6886 u80 80),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u128 128),(R (R Z7781 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z268 78),Z5114,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1363,Z5986,Z1363,Z1363⟩,⟨Z2639,(R Z7071 u80 80),Z2639,Z2639⟩,Z3593⟩,⟨⟨(R u4 Z561 4),Z5394,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u38 Z1723 38),(R Z6342 u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u53 Z2760 53),Z7263,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3835⟩,⟨⟨Z885,(R (R Z5540 u39 39) u103 103),Z885,Z885⟩,⟨(R u57 Z2086 57),Z6642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2998 u106 106) u114 114),(R (R Z7500 u64 64) u128 128),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4679 u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u23 Z1154 23),(R Z5788 u106 106),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2346,Z6921,Z2346,Z2346⟩,⟨Z3373,(R (R Z7852 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z352 4),Z5161,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R (R Z6100 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2680,(R Z7129 u94 94),Z2680,Z2680⟩,Z3677⟩,⟨⟨(R u78 Z633 78),Z5417,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1818,(R Z6410 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2834 117),(R Z7305 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3876⟩,⟨⟨(R Z966 u87 87),(R Z5573 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2149,Z6694,Z2149,Z2149⟩,⟨(R u121 Z3037 121),(R (R Z7545 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4714,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z5826 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2428 112),Z6946,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3483⟩,⟨⟨(R u65 Z421 65),(R Z5322 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1518,(R Z6174 u80 80),Z1518,Z1518⟩,⟨(R u53 Z2722 53),Z7179,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3730⟩,⟨⟨(R u15 Z708 15),(R (R Z5464 u91 91) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1859 68),Z6484,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2906 u128 128),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4148 u39 39) u103 103)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5714 u39 39) u103 103) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2212,Z6751,Z2212,Z2212⟩,⟨(R Z3099 u128 128),(R Z7633 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R (R (R Z4530 u39 39) u103 103) u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5078 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1312 u58 58),(R Z5862 u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3546⟩,⟨⟨(R Z490 u106 106),(R (R Z5370 u39 39) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z6242,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u117 Z2742 117),Z7202,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3784⟩,⟨⟨(R u15 Z724 15),(R (R Z5497 u91 91) u114 114),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u38 Z1933 38),(R Z6546 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2933 121),(R Z7464 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5740 u39 39) u103 103) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2237,Z6810,Z2237,Z2237⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z7729 u64 64) u128 128),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩,(R Z4560 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4574 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z5745 u39 39) u103 103),Z1076,Z1076⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7743 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5091 u39 39) u91 91) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1328,Z5867,Z1328,Z1328⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7035 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5376 u106 106) u114 114),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6294 u80 80),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u117 Z2748 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R Z5505 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1945 38),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2938 121),(R Z7479 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5776 u106 106) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2316,(R Z6902 u80 80),Z2316,Z2316⟩,⟨Z3317,(R (R Z7807 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z5145 u39 39) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1403,(R (R Z6026 u64 64) u128 128),Z1403,Z1403⟩,⟨Z2660,(R Z7079 u80 80),Z2660,Z2660⟩,Z3601⟩,⟨⟨(R u68 Z580 68),(R Z5405 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z6354,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u117 Z2783 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3854⟩,⟨⟨Z911,(R Z5547 u106 106),Z911,Z911⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),Z7514,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R (R Z4328 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4686 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1192 23),(R Z5806 u114 114),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u38 Z2356 38),(R (R Z6931 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3413⟩,⟨⟨(R u68 Z372 68),Z5171,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,Z6122,Z1473,Z1473⟩,⟨Z2698,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2698,Z2698⟩,Z3707⟩,⟨⟨(R u78 Z685 78),(R Z5428 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1831 4),Z6430,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2878,(R (R Z7352 u64 64) u128 128),Z2878,Z2878⟩,Z3881⟩,⟨⟨(R u4 Z973 4),Z5581,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2161 u58 58),(R (R Z6710 u64 64) u128 128),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3072,Z7586,Z3072,Z3072⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4721,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1279 121),Z5833,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2481 112),(R (R Z6991 u64 64) u128 128),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3496⟩,⟨⟨(R u65 Z430 65),(R Z5330 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u23 Z1564 23),(R Z6193 u94 94),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u53 Z2728 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩,⟨⟨(R u15 Z713 15),(R Z5473 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1865,Z6502,Z1865,Z1865⟩,⟨(R Z2911 u128 128),(R (R (R Z7443 u64 64) u80 80) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4168 u114 114)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5721 u39 39) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2221,(R Z6787 u80 80),Z2221,Z2221⟩,⟨Z3105,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3105,Z3105⟩,(R (R Z4540 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4581 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z5750 u39 39) u103 103),Z1088,Z1088⟩,⟨(R Z2264 u48 48),(R (R Z6862 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3232 u64 64),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5099 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1335 u94 94),Z5871,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2582 u58 58),Z7040,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3581⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5381 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1680,(R Z6306 u80 80),Z1680,Z1680⟩,⟨Z2753,(R Z7253 u94 94),Z2753,Z2753⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5532 u39 39) u103 103) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z2042 38),Z6606,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u121 Z2942 121),(R Z7486 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4632,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5780 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2321,Z6909,Z2321,Z2321⟩,⟨Z3337,(R (R Z7826 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z339 4),(R Z5152 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),Z6038,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2666,Z7093,Z2666,Z2666⟩,Z3621⟩,⟨⟨(R u68 Z592 68),Z5409,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z6372,Z1789,Z1789⟩,⟨(R u53 Z2807 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩,⟨⟨(R Z916 u114 114),Z5555,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u121 Z2128 121),Z6677,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R Z7522 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4696,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 Z1222 96),Z5812,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u78 Z2384 78),(R Z6937 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩,⟨⟨Z387,Z5189,Z387,Z387⟩,⟨(R Z1496 u94 94),Z6142,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2713 u114 114),(R (R Z7151 u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3716⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5455 u39 39) u91 91) u103 103),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u4 Z1837 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2891,(R (R Z7369 u64 64) u128 128),Z2891,Z2891⟩,Z3885⟩,⟨⟨(R u4 Z982 4),Z5585,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2194,Z6722,Z2194,Z2194⟩,⟨(R Z3076 u58 58),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩,Z4410⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4728,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1296,Z5837,Z1296,Z1296⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3530⟩,⟨⟨Z450,Z5336,Z450,Z450⟩,⟨(R u23 Z1568 23),Z6218,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u53 Z2735 53),(R Z7193 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩,⟨⟨(R u15 Z717 15),(R Z5480 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1914 117),Z6526,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2926 57),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4178⟩,⟨⟨Z1023,(R (R (R Z5726 u39 39) u103 103) u114 114),Z1023,Z1023⟩,⟨Z2225,Z6795,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7684 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4546 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4585 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z5759 u106 106),Z1098,Z1098⟩,⟨(R u112 Z2274 112),(R (R Z6883 u64 64) u128 128),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3237,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u38 Z244 38),Z5107,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨(R Z1339 u94 94),Z5974,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2621,(R (R Z7052 u64 64) u128 128),Z2621,Z2621⟩,Z3586⟩,⟨⟨(R u4 Z555 4),Z5389,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R Z6326 u80 80),Z1706,Z1706⟩,⟨(R u53 Z2757 53),Z7259,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3829⟩,⟨⟨Z873,(R (R Z5537 u39 39) u103 103),Z873,Z873⟩,⟨(R u112 Z2076 112),Z6630,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2973 121),Z7492,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4674 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u23 Z1147 23),(R Z5785 u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2342,Z6915,Z2342,Z2342⟩,⟨Z3353,(R (R Z7848 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z346 4),(R Z5156 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),Z6092,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2677,(R (R Z7117 u64 64) u128 128),Z2677,Z2677⟩,Z3671⟩,⟨⟨Z619,Z5413,Z619,Z619⟩,⟨(R Z1814 u103 103),(R (R Z6400 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7299 u80 80),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3873⟩,⟨⟨(R u23 Z935 23),Z5562,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2140,(R (R Z6686 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u121 Z3027 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4704,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1231 u87 87),(R Z5823 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u15 Z2414 15),(R Z6943 u80 80),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3470⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5316 u39 39) u91 91) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1505,(R (R Z6166 u64 64) u128 128),Z1505,Z1505⟩,⟨Z2717,(R (R Z7171 u64 64) u128 128),Z2717,Z2717⟩,Z3726⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R Z5461 u39 39) u91 91) u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u68 Z1853 68),Z6468,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2898,(R (R Z7396 u64 64) u128 128),Z2898,Z2898⟩,(R Z4130 u91 91)⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z5711 u39 39) u103 103) u106 106) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2204,Z6740,Z2204,Z2204⟩,⟨Z3093,(R (R Z7626 u64 64) u128 128),Z3093,Z3093⟩,(R (R (R Z4516 u39 39) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5073 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,(R Z5859 u114 114),Z1305,Z1305⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z7015 u64 64) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3538⟩,⟨⟨(R Z466 u14 14),(R (R Z5364 u39 39) u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u15 Z1572 15),(R (R Z6230 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u117 Z2739 117),(R Z7199 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩,⟨⟨(R u15 Z721 15),(R Z5486 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u38 Z1926 38),(R Z6534 u94 94),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u121 Z2930 121),(R Z7461 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4186⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5730 u39 39) u103 103),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2234,(R (R Z6805 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R Z4552 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4599 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5766 u106 106),Z1105,Z1105⟩,⟨(R Z2292 u106 106),Z6888,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3259 u128 128),(R (R Z7786 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z277 u102 102),(R (R (R Z5138 u39 39) u103 103) u106 106),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1364,(R Z5990 u94 94),Z1364,Z1364⟩,⟨Z2645,(R Z7074 u80 80),Z2645,Z2645⟩,Z3594⟩,⟨⟨(R u4 Z563 4),Z5395,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u38 Z1724 38),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z7264 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3837⟩,⟨⟨Z887,(R (R Z5541 u39 39) u103 103),Z887,Z887⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,Z7501,Z2999,Z2999⟩,Z4312⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4680 u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u23 Z1155 23),(R Z5790 u114 114),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2347,Z6923,Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u4 Z353 4),Z5164,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1469,Z6102,Z1469,Z1469⟩,⟨Z2681,(R Z7131 u94 94),Z2681,Z2681⟩,Z3689⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5420 u39 39) u91 91) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1822 4),Z6414,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2843 117),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3877⟩,⟨⟨(R Z967 u91 91),(R Z5574 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2151,(R (R Z6697 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z7557,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4716,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),(R Z5827 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2430 112),(R (R Z6958 u64 64) u128 128),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3489⟩,⟨⟨(R u65 Z422 65),(R Z5323 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6178,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2724 53),Z7180,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3732⟩,⟨⟨(R u15 Z709 15),(R (R Z5469 u91 91) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1860 68),Z6486,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2907 u128 128),(R Z7420 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2213,Z6755,Z2213,Z2213⟩,⟨(R Z3100 u128 128),Z7635,(R Z3100 u128 128),(R Z3100 u128 128)⟩,(R (R (R Z4532 u39 39) u103 103) u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5080,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1313 u58 58),Z5863,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3563⟩,⟨⟨Z493,(R (R Z5371 u39 39) u103 103),Z493,Z493⟩,⟨(R u96 Z1637 96),Z6258,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2743 117),(R Z7205 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩,⟨⟨(R u15 Z725 15),(R (R Z5498 u91 91) u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u38 Z1935 38),(R Z6550 u94 94),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u121 Z2934 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4258⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5741 u39 39) u103 103) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2238,(R (R Z6817 u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z3182 u64 64),(R (R Z7731 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4566 u106 106) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25201 ok25201)
