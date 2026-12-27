import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26442 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214255623) (lf 90117) (lf 90117)) (node (lf 3959791659) (lf 126458467762266) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 15235153968) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 114362497499206) (lf 974947) (lf 974947))) (node (node (lf 2885787659) (lf 117653515960325) (lf 2885787659) (lf 2885787659)) (node (lf 16174686353) (lf 139646433067060) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 990879888481452046) (lf 1777753) (lf 1777753)) (lf 1720444884832141374)) (node (node (lf 46732801122323) (lf 1144027564110495822) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224218816401005428890) (lf 1080966172667183162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025113761) (lf 122060555862038) (lf 123710025113761) (lf 123710025113761)) (lf 3391789)) (node (node (lf 990895282450497676) (lf 15301640244) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1646665) (lf 8855446081551400173658) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 122060555993126) (lf 1941707) (lf 1941707)) (lf 3539291))) (node (node (node (lf 1204363) (lf 14630469639) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 138554572243056) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 15235416144) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1126034062429536434) (lf 1818844) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 9887797105876965343236) (lf 139646432870407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 1080987063388209204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272217) (lf 14765113358) (lf 15101272217) (lf 15101272217)) (lf 3211529)) (node (node (lf 3825410071) (lf 1080983764853276677) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044470) (lf 9371972912422530613306) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859779) (lf 7305649331493499338784) (lf 1859779) (lf 1859779)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 139650191573046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 9298194966416557129828) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 14899609648) (lf 8389501029) (lf 8389501029)) (lf 3260777))) (node (node (node (lf 122887) (lf 16912449541) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 1035922479140929580) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 84671790792716) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575)) (node (node (lf 3288473613) (lf 1080966172666970117) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 981884780365316150) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 96766955749396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 14564139161) (lf 1144039658134208517) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 1135026961187029068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 990910676015448096) (lf 65427854647335) (lf 65427854647335)) (lf 3227975)) (node (node (lf 30239321546787) (lf 15033172044) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 1022407284896333838) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 114361826607184) (lf 7584211023) (lf 7584211023)) (lf 3506547))) (node (node (node (lf 1384583) (lf 963864887183458348) (lf 1384583) (lf 1384583)) (node (lf 1071961176731369638) (lf 8855446056262632734764) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12618104419557713788950) (lf 108861046964236) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1711436586065756268)) (node (node (lf 1204243) (lf 126452763508812) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 8486529194683838267446) (lf 12416639129) (lf 12416639129)) (node (lf 9371954918371161194702) (lf 990879889018322966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211553)) (node (node (lf 14832328845) (lf 117659287601196) (lf 14832328845) (lf 14832328845)) (node (lf 56630151012419) (lf 9371927887421373104206) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960214593576) (lf 108862657576996) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473749)) (node (node (lf 3825541159) (lf 14630469716) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945487) (lf 1022407286104293408) (lf 122609573945487) (lf 122609573945487)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 622597) (lf 548875) (lf 548875)) (node (lf 10994520700901422022666) (lf 125359358771296) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 101553310987325458780586000) (lf 1540195) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 14765572166) (lf 811059) (lf 811059))) (node (node (lf 2885902347) (lf 125351036878853) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 117653516222516) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 91268994875406) (lf 53332287332425) (lf 53332287332425)) (lf 140204511707326)) (node (node (lf 83572884127876) (lf 125353386082388) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 8855401027962940342330) (lf 16980091067) (lf 16980091067)) (node (lf 123709622460577) (lf 10067181590) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)) (node (node (lf 6509830161) (lf 17046683700) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 9298185953719744233562) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 12617908272) (lf 1958091) (lf 1958091)) (lf 3473761))) (node (node (node (lf 1597587) (lf 15033171975) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 981879282806980652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1859806) (lf 6107603027) (lf 6107603027)) (lf 8389566517)) (node (node (lf 774698310208405636) (lf 981884783385329718) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716797751741530148) (lf 1144039658134208564) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1558312547387064346) (lf 6789077440436839301140) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3326217)) (node (node (lf 5972893717) (lf 1144034161180262490) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 1008919572671742028) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 7674638256163890004000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 9372026979807314968678) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 114361557975096) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 1171591) (lf 17046683653) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 8855364991469339918380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 7969714092754625363980) (lf 64327135043605) (lf 64327135043605)) (lf 16376332472)) (node (node (lf 5436219409) (lf 5637767173) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552530086) (lf 8043708257722201391158) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16980386013) (lf 990899680093700116) (lf 16980386013) (lf 16980386013)) (lf 3326229)) (node (node (lf 1270046982567772170) (lf 1135033558861054054) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 46734412161093) (lf 1080987063388209228) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 10738270240) (lf 131407143297191) (lf 131407143297191)) (lf 3440973)) (node (node (lf 10847144904496058220550) (lf 16912449612) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 1022431474152505358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194343) (lf 14765490280) (lf 16175194343) (lf 16175194343)) (lf 3187075))) (node (node (node (lf 1384581) (lf 1026915281966759980) (lf 1384581) (lf 1384581)) (node (lf 1071961176328683662) (lf 981884780365135924) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311441748119) (lf 14899314700) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065756268)) (node (node (lf 5570256915) (lf 131950455947340) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 102260219150394) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621446862) (lf 990888685111476246) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3359011)) (node (node (lf 14832378005) (lf 126455380754476) (lf 14832378005) (lf 14832378005)) (node (lf 98531217821732469624815622) (lf 9372081009808703979598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 120957285761060) (lf 892971) (lf 892971)) (lf 3473751)) (node (node (lf 7046766629) (lf 16107044948) (lf 7046766629) (lf 7046766629)) (node (lf 122609439662223) (lf 124805308022816) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191877809) (lf 7969930296323065118788) (lf 132507191877809) (lf 132507191877809)) (lf 1105925)))) (node (node (node (node (lf 1138821) (lf 13825531982) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 139653010145376) (lf 1400995) (lf 1400995)) (node (lf 132506252353743) (lf 12751495230) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 122060556337232) (lf 2007267) (lf 2007267))) (node (node (lf 13624254603) (lf 126452763508788) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 981902372551442484) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565912) (lf 120958896685070) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 139647037456468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714698912) (lf 104463939911706) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375413)) (node (node (lf 123156108083344) (lf 12214501430) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 9372081016405773746266) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 7969885249331675054128) (lf 2056395) (lf 2056395)) (lf 3391845))) (node (node (node (lf 172037) (lf 15435874309) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 837764093791649836) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586627) (lf 6493893502061884063756) (lf 6107586627) (lf 6107586627)) (lf 2072821)) (node (node (lf 13892706443) (lf 1135007170581987382) (lf 13892706443) (lf 13892706443)) (node (lf 65425170178103) (lf 7600896327959819272246) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610379350171) (lf 6789122476433113088020) (lf 122610379350171) (lf 122610379350171)) (lf 3260685)) (node (node (lf 10268893333) (lf 1144037459715145824) (lf 10268893333) (lf 10268893333)) (node (lf 175925618933792) (lf 119852807913548) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705543946405) (lf 12617777184) (lf 134705543946405) (lf 134705543946405)) (lf 3408193)) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521035) (lf 1022407284762116108) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 972881985733853246) (lf 16175177901) (lf 16175177901)) (lf 3408241))) (node (node (node (lf 335879) (lf 94566925893676) (lf 335879) (lf 335879)) (node (lf 12819243175) (lf 1144008871808499756) (lf 12819243175) (lf 12819243175)) (node (lf 12544308434414017740820) (lf 96766418878476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1040507)) (node (node (lf 14026940559) (lf 119852807847943) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 1144014369366638646) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 122060555845652) (lf 140202833862875) (lf 140202833862875)) (lf 3277079)) (node (node (lf 14698373275) (lf 1135039056419192944) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 1080989262411497548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008761233574) (lf 990893084097576996) (lf 127008761233574) (lf 127008761233574)) (lf 3408207)) (node (node (lf 11342766243) (lf 119860592590926) (lf 11342766243) (lf 11342766243)) (node (lf 1695823) (lf 16845488142) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 107764890763326) (lf 17114718439) (lf 17114718439)) (lf 3416479))) (node (node (node (lf 1646737) (lf 1135001673158066220) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 1080966172666970164) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 6124994650483552600078) (lf 122609976631495) (lf 122609976631495)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 139646433067015) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1080966172667117626) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556769360) (lf 12617695254) (lf 193520556769360) (lf 193520556769360)) (lf 3195173)) (node (node (lf 12684796045) (lf 12214255668) (lf 12684796045) (lf 12684796045)) (node (lf 118211393151171) (lf 1144037459110920276) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 792724800862027814) (lf 909355) (lf 909355)) (lf 3227993)) (node (node (lf 11342766245) (lf 123159664394326) (lf 11342766245) (lf 11342766245)) (node (lf 8781587041621250719886) (lf 1022431475628900388) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1085498367919390896) (lf 990910678431367236) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 11543085061)))) (node (node (node (node (lf 1138823) (lf 14362386518) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 139653278580836) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898670280) (lf 15235317828) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056371) (lf 122060556402776) (lf 2056371) (lf 2056371))) (node (node (lf 13624369291) (lf 131948911951879) (lf 13624369291) (lf 13624369291)) (node (lf 12282388643) (lf 1080983764853276724) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 990906276760911886) (lf 15101272279) (lf 15101272279)) (lf 3514795)) (node (node (lf 963870386017198214) (lf 1026940568519524357) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325111) (lf 9298167921729048674362) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 114359544709146) (lf 843875) (lf 843875)) (lf 3408183)) (node (node (lf 87650737709102135901454371) (lf 125356540198966) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 9371972933313251541088) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661)) (lf 3539301))) (node (node (node (lf 1220741) (lf 16107044869) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 927836086473424940) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 2214731791) (lf 963872580610506757) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 8264979114614571089974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 6789140490831622602772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211535)) (node (node (lf 12416393365) (lf 1080989263820882020) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 139646433132620) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 990900780410650656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)) (node (node (lf 1026913085091496068) (lf 13825065036) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 1022431474018287628) (lf 14698504387) (lf 14698504387)) (node (lf 1135039063399366828) (lf 107764756840516) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3359091))) (node (node (node (lf 598057) (lf 94566926090284) (lf 598057) (lf 598057)) (node (lf 16040468623) (lf 8855419034664868462636) (lf 16040468623) (lf 16040468623)) (node (lf 65426915254343) (lf 104463000387596) (lf 65426915254343) (lf 65426915254343)) (lf 2089211)) (node (node (lf 11879587985) (lf 125351037075461) (lf 11879587985) (lf 11879587985)) (node (lf 3825655833) (lf 8412697182392592056374) (lf 3825655833) (lf 3825655833)) (node (lf 122610245099727) (lf 6051252714582900473878) (lf 122610245099727) (lf 122610245099727)) (lf 3244315)) (node (node (lf 14832378011) (lf 102266124582956) (lf 14832378011) (lf 14832378011)) (node (lf 1026930679425286276) (lf 1144046255204073548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 12617809956) (lf 62129454227529) (lf 62129454227529)) (lf 3260753)) (node (node (lf 8486322021408760414342) (lf 131955220676686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609573945547) (lf 15234940950) (lf 122609573945547) (lf 122609573945547)) (node (lf 2089199) (lf 122060556189758) (lf 2089199) (lf 2089199)) (lf 3539325))) (node (node (node (lf 7379454317793767374980) (lf 100064484048948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 123151745384500) (lf 11879686313) (lf 11879686313)) (node (lf 999917878962176150) (lf 5903651735997144842254) (lf 999917878962176150) (lf 999917878962176150)) (lf 9335178535360133824700)) (node (node (lf 12013756563) (lf 1026933971449659397) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 8855364999165921312826) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025212113) (lf 108861718052886) (lf 123710025212113) (lf 123710025212113)) (lf 3260711)) (node (node (lf 846764701211852940) (lf 688180) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8486430125394151096454) (lf 9371927891819419615318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 12617826342) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835)) (node (node (lf 12416524453) (lf 138552827412566) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 14765555780) (lf 974965) (lf 974965)) (lf 425991))))) (node (node (node (node (node (lf 90119) (lf 12214919222) (lf 90119) (lf 90119)) (node (lf 3020251147) (lf 131956025983066) (lf 3020251147) (lf 3020251147)) (node (lf 62127843418185) (lf 11812167728) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 990910678565584966) (lf 974931) (lf 974931))) (node (node (lf 5033271307) (lf 119852807651333) (lf 5033271307) (lf 5033271307)) (node (lf 132503030833321) (lf 1008919572671742004) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 87970459942926) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832075838)) (node (node (lf 46732801155093) (lf 119855827861588) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 1135009369000935482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 120956346236950) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)) (node (node (lf 990895282853150860) (lf 15435874356) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4899528773) (lf 9371954915616207143002) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 14765309990) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 1335435) (lf 14630838362) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 139654083887216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898621072) (lf 1859804) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007157) (lf 1802344) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 139647037456436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 1144037459110920244) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 14899331086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227913)) (node (node (lf 5972893719) (lf 1135026961791287386) (lf 5972893719) (lf 5972893719)) (node (lf 4228325425) (lf 9372026955618059157562) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 7969732118148251156512) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 1351717) (lf 12482871354) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 9371981942711529554020) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693645) (lf 11812012080) (lf 7315693645) (lf 7315693645)) (lf 3309929))) (node (node (node (lf 188423) (lf 16912523388) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 1080958476085723180) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610181) (lf 6493974566855176880140) (lf 64327403610181) (lf 64327403610181)) (lf 16443449529)) (node (node (lf 5435957261) (lf 1080966174076698682) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1035927976699068470) (lf 105015777091735) (lf 105015777091735)) (node (lf 139103322218715) (lf 120958896734228) (lf 139103322218715) (lf 139103322218715)) (lf 3195157)) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1144034160575987788) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 120957017325600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 56628540153895) (lf 15301640268) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1022408384407977998) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 13960183888) (lf 8523735143) (lf 8523735143)) (lf 3539315))) (node (node (node (lf 1646727) (lf 981879282806915077) (lf 1646727) (lf 1646727)) (node (lf 1071953479747289230) (lf 9371954890327439704108) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12618104419007622332438) (lf 990906276626694156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436586065756268)) (node (node (lf 1543675923) (lf 126452897726540) (lf 1543675923) (lf 1543675923)) (node (lf 101717040758936) (lf 9298194941127789690934) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008928926708973774) (lf 87970996813846) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244321)) (node (node (lf 14832607387) (lf 119858310889516) (lf 14832607387) (lf 14832607387)) (node (lf 56630687948871) (lf 8412724217184495861838) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 114360215797796) (lf 909421) (lf 909421)) (lf 3490133)) (node (node (lf 7046766631) (lf 15033172052) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 1022413883174158368) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992464) (lf 990900782826569796) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 1089612) (lf 548883) (lf 548883)) (node (lf 1417387) (lf 126458870415456) (lf 1417387) (lf 1417387)) (node (lf 101553901283135817486237712) (lf 1859772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 14899789894) (lf 679987) (lf 679987))) (node (node (lf 9597722763) (lf 125353251864628) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 125351037141044) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 990888684574605326) (lf 53332287332377) (lf 53332287332377)) (lf 140204511576254)) (node (node (lf 1237015) (lf 131948912214021) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 8265123232001670463546) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 6493974574551758274586) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)) (node (node (lf 1297089471455625232) (lf 102266795671606) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 104465416306736) (lf 1958059) (lf 1958059)) (lf 3490145))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786243596) (lf 1080958476085526572) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933443) (lf 2056414) (lf 5704933443) (lf 5704933443)) (lf 7852564565)) (node (node (lf 1215980696489771014) (lf 1026920777309929477) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11363716797751741530132) (lf 1080990361923141684) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1558312547386998810) (lf 7969669061156398088212) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178765)) (node (node (lf 3825475609) (lf 1026943869403299936) (lf 3825475609) (lf 3825475609)) (node (lf 175926021652528) (lf 1026933971449659468) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280612) (lf 7969786161343779700768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214723) (lf 1022395190134030348) (lf 5302214723) (lf 5302214723)) (node (lf 7315497005) (lf 120958627938360) (lf 7315497005) (lf 7315497005)) (lf 3506539))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 963864884029325356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623812) (lf 87970325725196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16376332472)) (node (node (lf 9731956877) (lf 9060384844) (lf 9731956877) (lf 9731956877)) (node (lf 855785096552530070) (lf 9298086854736732602422) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 138553499295962) (lf 107762072190996) (lf 138553499295962) (lf 138553499295962)) (lf 3162391)) (node (node (lf 1270064574753816586) (lf 1135033558256893959) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 55531042054213) (lf 1135030259721961548) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704518) (lf 990888686051000356) (lf 130857387704518) (lf 130857387704518)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 17046683724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827885064449117683724) (lf 124809469083662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 1802428) (lf 17114734831) (lf 17114734831)) (lf 3219847))) (node (node (node (lf 1646725) (lf 1035922481221517356) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1080963973643681844) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 9396092940) (lf 122610110881991) (lf 122610110881991)) (lf 208915598835820)) (node (node (lf 10134659219) (lf 138547391594572) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 981886979388571706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144036915530088654) (lf 96767089967126) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424547)) (node (node (lf 12684894349) (lf 131952938975276) (lf 12684894349) (lf 12684894349)) (node (lf 118211393167559) (lf 1080981565829988436) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 14765293604) (lf 909411) (lf 909411)) (lf 3490135)) (node (node (lf 3825606697) (lf 16912449620) (lf 3825606697) (lf 3825606697)) (node (lf 131406606491791) (lf 15235022880) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057660081) (lf 990906280384790596) (lf 132507057660081) (lf 132507057660081)) (lf 9060122629)))) (node (node (node (node (lf 1204357) (lf 688133) (lf 1204357) (lf 1204357)) (node (lf 1532075) (lf 126459138850916) (lf 1532075) (lf 1532075)) (node (lf 132505178595473) (lf 16845881406) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 14765654096) (lf 2007251) (lf 2007251))) (node (node (lf 10403045515) (lf 126450682724359) (lf 10403045515) (lf 10403045515)) (node (lf 3959840803) (lf 1080981565829988404) (lf 3959840803) (lf 3959840803)) (node (lf 12691760790363645214744) (lf 12617629710) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227907)) (node (node (lf 819738705199775878) (lf 981902372551442437) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341883) (lf 9371927876426256826426) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976446263456) (lf 7969885237237047148570) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424565)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 8486529217773582450784) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 990900781484392496) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 303109) (lf 15436128358) (lf 303109) (lf 303109)) (node (lf 103915460059277) (lf 837764094328520748) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 7674485122781442850828) (lf 14698602707) (lf 14698602707)) (lf 2007269)) (node (node (lf 927820697673220230) (lf 1135007170716205110) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772698647) (lf 837769591886659638) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 7969714097152671875092) (lf 121510733373595) (lf 121510733373595)) (lf 3293453)) (node (node (lf 10805780631) (lf 1035953267547095140) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 125351037141068) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 104464342564896) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522881)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893198019) (lf 1022408384273760268) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 12752224318) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 204817) (lf 819749699107340332) (lf 204817) (lf 204817)) (node (lf 11879637135) (lf 8043744281021662281772) (lf 11879637135) (lf 11879637135)) (node (lf 12544308436063486509076) (lf 120958896668684) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1007707)) (node (node (lf 10805715085) (lf 123151745384453) (lf 10805715085) (lf 10805715085)) (node (lf 3825655861) (lf 8486466144289054965814) (lf 3825655861) (lf 3825655861)) (node (lf 123710025162959) (lf 120956212019220) (lf 123710025162959) (lf 123710025162959)) (lf 3326231)) (node (node (lf 981886983751221386) (lf 1144052852877934716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115941660810297348) (lf 1144039658134208588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 882808892064038948) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457359)) (node (node (lf 15503532199) (lf 123159127523406) (lf 15503532199) (lf 15503532199)) (node (lf 44535523106831) (lf 124804502716436) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 108864402407486) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 1384601) (lf 1144008871808172037) (lf 1384601) (lf 1384601)) (node (lf 7583703081) (lf 113254932774964) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631447) (lf 7305586271203111387150) (lf 122609976631447) (lf 122609976631447)) (lf 1139548161054703804)) (node (node (lf 10403111059) (lf 139647037456460) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559987) (lf 1144016568389828666) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520556769312) (lf 104463671476246) (lf 193520556769312) (lf 193520556769312)) (lf 3227941)) (node (node (lf 14832279693) (lf 12482723892) (lf 14832279693) (lf 14832279693)) (node (lf 127007486173379) (lf 1144039658134208596) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 96768163708966) (lf 811083) (lf 811083)) (lf 3277145)) (node (node (lf 11879653543) (lf 125358687682646) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297806) (lf 124809469263908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1085498367919390896) (lf 972885278631592004) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 11543085063)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 124809469542470) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 14765719640) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 138546787024901) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1135026961187029044) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 114358739402766) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 963870385950048390) (lf 1026940570734198874) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 811043) (lf 14765211674) (lf 811043) (lf 811043)) (lf 3424567)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 9298194964217533874272) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 118759067680816) (lf 8389533805) (lf 8389533805)) (lf 3424615))) (node (node (node (lf 1351813) (lf 16107217008) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 94563637755948) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 81373255860236) (lf 14698569875) (lf 14698569875)) (lf 8523800631)) (node (node (lf 3288473615) (lf 981886979388424197) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 8855274924974350483510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 7231862348601457147924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244303)) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 1008926169741606988) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 108862389141536) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 1026915284114751620) (lf 688204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504331) (lf 124803965845516) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 13154877508) (lf 1957999) (lf 1957999)) (lf 3391859))) (node (node (node (lf 79791760605869320014184452) (lf 94567060308012) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819193999) (lf 9298140892434703007788) (lf 12819193999) (lf 12819193999)) (node (lf 48934106488855) (lf 990899679556829196) (lf 48934106488855) (lf 48934106488855)) (lf 2056411)) (node (node (lf 14027071633) (lf 125353251864652) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 8486484158687564480566) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 6493974572352735019030) (lf 140202699612375) (lf 140202699612375)) (lf 3277083)) (node (node (lf 12684845205) (lf 11543347244) (lf 12684845205) (lf 12684845205)) (node (lf 125357547602052) (lf 1144052852273938508) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227497) (lf 104464611000356) (lf 62129454227497) (lf 62129454227497)) (lf 3342673)) (node (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1022407285701640218) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 14765506622) (lf 1958095) (lf 1958095)) (lf 3359103))) (node (node (node (lf 1138699) (lf 8926101556) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 125351037075508) (lf 11879686289) (lf 11879686289)) (node (lf 972895731106496662) (lf 84671925010446) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089087)) (node (node (lf 14161240211) (lf 1026933973798649934) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 9298086856935755857978) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212065) (lf 990906277297782806) (lf 123710025212065) (lf 123710025212065)) (lf 3326247)) (node (node (lf 990879889287708812) (lf 14362001460) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486466154191170060422) (lf 8855473100950141190230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 104464745218086) (lf 1958125) (lf 1958125)) (lf 3440987)) (node (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412365) (lf 124809469280294) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 14899773508) (lf 958563) (lf 958563)) (lf 1105972))))) (node (node (node (node (node (lf 548871) (lf 12483338298) (lf 548871) (lf 548871)) (node (lf 3959775267) (lf 138553095848026) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192781) (lf 16845766704) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 122060556255302) (lf 974899) (lf 974899))) (node (node (lf 1812062219) (lf 119855693643828) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833297) (lf 1080977167783411764) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603593) (lf 90169483231246) (lf 48934106603593) (lf 48934106603593)) (lf 140203773386943)) (node (node (lf 10182836929063844724740) (lf 123154362794068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107373) (lf 1144016568389894202) (lf 12685107373) (lf 12685107373)) (node (lf 123709890961569) (lf 14765178902) (lf 123709890961569) (lf 123709890961569)) (lf 3457325)) (node (node (lf 1318945) (lf 16107044916) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 8486529214475047567450) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 14899527718) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 1597579) (lf 15033171973) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 139654889193596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 2056412) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1818728) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887797121270329483268) (lf 100064484229174) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 1080989262411497524) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 9530310670) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 2214797333) (lf 1135026961925505114) (lf 2214797333) (lf 2214797333)) (node (lf 4228325409) (lf 113255335444556) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 990882088712699936) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 24741763391523) (lf 113262180548666) (lf 24741763391523) (lf 24741763391523)) (node (lf 1663051) (lf 9372026978707803340900) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 12617973816) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 1144008871808434220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 7305631306099873546252) (lf 48933972254741) (lf 48933972254741)) (lf 1999064)) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1144014369366573110) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 12617678868) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 50031738707987) (lf 1144039658738401380) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412128323) (lf 1026943867054456908) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 14765260832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 56628540137507) (lf 15435874380) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162629) (lf 1022418280012775438) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 120960776110168) (lf 7449927759) (lf 7449927759)) (lf 3252619))) (node (node (node (lf 1187973) (lf 981879285692973100) (lf 1187973) (lf 1187973)) (node (lf 1071961176731369614) (lf 9372026947921477763116) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122610110882003) (lf 114358605185036) (lf 122610110882003) (lf 122610110882003)) (lf 208915598884980)) (node (node (lf 1812111379) (lf 131948912148485) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 90170020102166) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277089)) (node (node (lf 10805747853) (lf 123156845821996) (lf 10805747853) (lf 10805747853)) (node (lf 98530627489893313900199942) (lf 9298167932724164952142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 118758262374436) (lf 893027) (lf 893027)) (lf 3539285)) (node (node (lf 3288670245) (lf 15301640276) (lf 3288670245) (lf 3288670245)) (node (lf 122609439695047) (lf 1022424878290599968) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510992432) (lf 891820485338775620) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 622599) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 131956428636256) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298454544) (lf 1540219) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 13288407110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403029131) (lf 125351036878855) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 131948912214068) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438565960) (lf 96766553096206) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1148555359906676926)) (node (node (lf 10256632912558071889926) (lf 138547525812308) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 138551150198956) (lf 8412697184591615311930) (lf 138551150198956) (lf 138551150198956)) (node (lf 8302034753247350751392) (lf 96767358402586) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260721)) (node (node (lf 15100813465) (lf 12214435894) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 9371981937213971415130) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 990899681972748336) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 15301910628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 8043600165833586163756) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933395) (lf 1859688) (lf 5704933395) (lf 5704933395)) (lf 7852564533)) (node (node (lf 9961593089371192508422) (lf 1026920779524898870) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716796102272647188) (lf 1144046255204073524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388194831515674) (lf 84672327663636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195149)) (node (node (lf 5972959257) (lf 1035951068658057312) (lf 5972959257) (lf 5972959257)) (node (lf 175926021652512) (lf 1135020364117164108) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598382910851810972958756) (lf 990888685782564896) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 123157785346106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1022401787203895308) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 14765457464) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (node (lf 12819243179) (lf 1035922479140995116) (lf 12819243179) (lf 12819243179)) (node (lf 12544182333624451366932) (lf 846766899294666764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1769656)) (node (node (lf 10805715087) (lf 117653516156933) (lf 10805715087) (lf 10805715087)) (node (lf 828762948696850582) (lf 963870381587464246) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025195735) (lf 108861583835156) (lf 123710025195735) (lf 123710025195735)) (lf 3211543)) (node (node (lf 14698111123) (lf 1135033558995271782) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1144037459110920268) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704486) (lf 96768029491236) (lf 130857387704486) (lf 130857387704486)) (lf 3490125)) (node (node (lf 10847144912192706764806) (lf 13825114190) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12249124497688531386380) (lf 124804100063246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194319) (lf 1818812) (lf 16175194319) (lf 16175194319)) (lf 3375485))) (node (node (node (lf 1253521) (lf 1080958477495304236) (lf 1253521) (lf 1253521)) (node (lf 3288703017) (lf 981886979388424244) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881943) (lf 81373390077966) (lf 122610110881943) (lf 122610110881943)) (lf 139104664527037)) (node (node (lf 10403094675) (lf 138547525812300) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1008908577555447866) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 855787293360242710) (lf 1843297) (lf 1843297)) (lf 3506467)) (node (node (lf 14832377997) (lf 138550008840236) (lf 14832377997) (lf 14832377997)) (node (lf 127007486189767) (lf 1144031961552699476) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007727) (lf 14899511332) (lf 1007727) (lf 1007727)) (lf 3178841)) (node (node (lf 7046832169) (lf 17046683732) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 1022408385884373028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124990160) (lf 936856481612562500) (lf 132507124990160) (lf 132507124990160)) (lf 9060319237)))) (node (node (node (node (lf 1335429) (lf 1089620) (lf 1335429) (lf 1335429)) (node (lf 1400971) (lf 131956697071716) (lf 1400971) (lf 1400971)) (node (lf 132506252353737) (lf 1022431477776384068) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 14899871824) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 131948911951877) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 1008926169741606964) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438467608) (lf 107761669537806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260675)) (node (node (lf 963853893275631750) (lf 1026938371845161046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 8412724206189379584058) (lf 8523341879) (lf 8523341879)) (node (lf 1013430876934635680) (lf 108861986488346) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473717)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 8855464099248444571744) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 108863462883376) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 565253) (lf 15435874311) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 8043618180232095678508) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 78074720927756) (lf 14430134467) (lf 14430134467)) (lf 16980549861)) (node (node (lf 1187857) (lf 102263641702458) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 7896044233139708969014) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 990879888884105236) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 12416393367) (lf 1035953267681312868) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 126450682986572) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 990899680899006496) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 774711505958748292) (lf 138550948364346) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698537163) (lf 124807187365900) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 936856487249707076) (lf 15906676909) (lf 15906676909)) (lf 3482023))) (node (node (node (lf 598033) (lf 837764097616855084) (lf 598033) (lf 598033)) (node (lf 12819243151) (lf 8265123224305089069100) (lf 12819243151) (lf 12819243151)) (node (lf 1761367) (lf 103363489103884) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 11879456909) (lf 123151745384455) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 9298122883533751631926) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202833862871) (lf 14765162516) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 10805797013) (lf 11543150636) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115943860034904068) (lf 1080990361923141708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243941) (lf 936852087592583204) (lf 62129454243941) (lf 62129454243941)) (lf 3211601)) (node (node (lf 12282290339) (lf 125358150811726) (lf 12282290339) (lf 12282290339)) (node (lf 12322920481182758551622) (lf 15234924564) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958119) (lf 114361960628286) (lf 1958119) (lf 1958119)) (lf 3473789))) (node (node (node (lf 1646745) (lf 1144008871808172039) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 5637767220) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 990874390923231246) (lf 122609976533143) (lf 122609976533143)) (lf 1139548161054572732)) (node (node (lf 12013723795) (lf 963883575726948357) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 8043708259921224646714) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556703776) (lf 7969885235038023893014) (lf 193520556703776) (lf 193520556703776)) (lf 3162407)) (node (node (lf 14832607381) (lf 622644) (lf 14832607381) (lf 14832607381)) (node (lf 127008023109831) (lf 1144046255204073556) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 101166210285606) (lf 811051) (lf 811051)) (lf 3342681)) (node (node (lf 12416524455) (lf 126458199326806) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125265038) (lf 124805576458276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507124760752) (lf 122060556238916) (lf 132507124760752) (lf 132507124760752)) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 14630469637) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 138553901154406) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360086160) (lf 124808529248336) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 14899937368) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 138547391594548) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1144034160575987764) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 118756785979406) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 1677910037) (lf 1026940570868416602) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 8855464078357723643962) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 14899429402) (lf 1876195) (lf 1876195)) (lf 3277113)) (node (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 9371981940512506298464) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 120958091067440) (lf 7584194637) (lf 7584194637)) (lf 3457383))) (node (node (node (lf 1613957) (lf 16107044871) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 981879282807177260) (lf 130304007577741) (lf 130304007577741)) (node (lf 981902380672499858) (lf 5903633720499123699724) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986798679)) (node (node (lf 5435957263) (lf 1026922976333217797) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730988573316399126) (lf 927841584031563830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 90169885884436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260687)) (node (node (lf 12416458905) (lf 1135032458745249799) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 1026940568519524428) (lf 13624729795) (lf 13624729795)) (node (lf 65427989127207) (lf 990906277968871456) (lf 65427989127207) (lf 65427989127207)) (lf 3342661)) (node (node (lf 1026915284316102788) (lf 14362001484) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 981897982089117834) (lf 15234859020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 13289095238) (lf 7584211047) (lf 7584211047)) (lf 3424627))) (node (node (node (lf 1187975) (lf 927836090298646572) (lf 1187975) (lf 1187975)) (node (lf 12819161231) (lf 9371927868729675431980) (lf 12819161231) (lf 12819161231)) (node (lf 65426780905495) (lf 107761535320076) (lf 65426780905495) (lf 65426780905495)) (lf 2056379)) (node (node (lf 14027202705) (lf 125351037075463) (lf 14027202705) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 9298140897932261146678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612367) (lf 6789122477532624715798) (lf 140202699612367) (lf 140202699612367)) (lf 3293467)) (node (node (lf 14832328853) (lf 113261241024556) (lf 14832328853) (lf 14832328853)) (node (lf 125357748953220) (lf 8265123242996786741326) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282128667113555558440) (lf 107763145932836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375445)) (node (node (lf 2751782949) (lf 139651802185806) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945543) (lf 1022413882771505178) (lf 122609573945543) (lf 122609573945543)) (node (lf 1974385) (lf 14899724350) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 1006739467) (lf 5100699655) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 126450682921012) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962077846) (lf 6493974567954688507918) (lf 999917878962077846) (lf 999917878962077846)) (lf 1720444884832141422)) (node (node (lf 7748434236364146507923) (lf 1035941173053407310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 963872580610719802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179345) (lf 114359276273686) (lf 123710025179345) (lf 123710025179345)) (lf 3244331)) (node (node (lf 990895282853200020) (lf 14630469684) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8486466157489772093574) (lf 9298194958719975735382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 108862791794726) (lf 1941731) (lf 1941731)) (lf 3473755)) (node (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 124805710676006) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 13154189380) (lf 958547) (lf 958547)) (lf 12214255621))))) (node (node (node (node (node (lf 155659) (lf 12483354682) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 139652607492186) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192777) (lf 124808529936464) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 120959567462470) (lf 811091) (lf 811091))) (node (node (lf 2885804043) (lf 119855827861556) (lf 2885804043) (lf 2885804043)) (node (lf 1080961228892078224) (lf 1135020364117164084) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348809) (lf 7305658328797149446158) (lf 53332287348809) (lf 53332287348809)) (lf 140204511707358)) (node (node (lf 10182981044251920580612) (lf 125351037140999) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100906021037) (lf 8043744288718243676218) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 14899396630) (lf 123709890896033) (lf 123709890896033)) (lf 3506477)) (node (node (lf 6509830169) (lf 16912449588) (lf 6509830169) (lf 6509830169)) (node (lf 5973286983) (lf 8855464095949909688410) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 101166881374256) (lf 2056431) (lf 2056431)) (lf 3408225))) (node (node (node (lf 1335443) (lf 15033475168) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 94563100688428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 15235530856) (lf 5839167571) (lf 5839167571)) (lf 8389566549)) (node (node (lf 11610988683) (lf 927841587856785462) (lf 11610988683) (lf 11610988683)) (node (lf 11363446580124630417428) (lf 1135032458745249844) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558312547387064394) (lf 5903633724897170210836) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3293449)) (node (node (lf 3825410069) (lf 1144034160575987717) (lf 3825410069) (lf 3825410069)) (node (lf 4228259873) (lf 981897974504865868) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 7305703374689027883040) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)) (node (node (lf 55528357437477) (lf 12482936890) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302231115) (lf 9372081021903331885156) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 990899682509619256) (lf 8389501005) (lf 8389501005)) (lf 3391851))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 8265069181109560524844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 7674566187574735667212) (lf 64327403610133) (lf 64327403610133)) (lf 1999032)) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 927841584434233398) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353243) (lf 104463537258516) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 50031738707979) (lf 1080990363332509798) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042021443) (lf 1035951066443415628) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 14899478560) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437)) (node (node (lf 10846928731713944436742) (lf 16107044940) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 14497054808) (lf 8523735119) (lf 8523735119)) (lf 3449251))) (node (node (node (lf 1253509) (lf 1026915279751708677) (lf 1253509) (lf 1253509)) (node (lf 1071961176731336846) (lf 9372080991117006307372) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 119311441748167) (lf 14765096972) (lf 119311441748167) (lf 119311441748167)) (lf 208915598884972)) (node (node (lf 1812127763) (lf 131950321729612) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 927843783054819386) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479630) (lf 7305658333195195957270) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326241)) (node (node (lf 12684894357) (lf 125355869110316) (lf 12684894357) (lf 12684894357)) (node (lf 98531217785703672605851654) (lf 9298194954321929224270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 122060555976740) (lf 893003) (lf 893003)) (lf 3424599)) (node (node (lf 3825541157) (lf 15435874388) (lf 3825541157) (lf 3825541157)) (node (lf 122609439694991) (lf 1022431475360464928) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510795824) (lf 108864805060676) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 138553498501216) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461164236816) (lf 2056380) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056437) (lf 972891875701358672) (lf 2056437) (lf 2056437))) (node (node (lf 11476770955) (lf 125353386082356) (lf 11476770955) (lf 11476770955)) (node (lf 3557187603) (lf 139646433132596) (lf 3557187603) (lf 3557187603)) (node (lf 103971162662587912732344344) (lf 101164599672846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162371)) (node (node (lf 10256777027746147745798) (lf 139646433132551) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 8855419042361449857082) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 12617728026) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873)) (node (node (lf 15100813457) (lf 113261912113206) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 9372026973210245202010) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 107763951239216) (lf 1859755) (lf 1859755)) (lf 3375461))) (node (node (node (lf 106501) (lf 15301927012) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 8855256905078282829868) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 5903597691702104670220) (lf 6107619411) (lf 6107619411)) (lf 7852433461)) (node (node (lf 1216014781350232070) (lf 1080963975053443126) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1499191) (lf 837769591349788726) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 6493974571253223391252) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 5973155865) (lf 1135030260460388448) (lf 5973155865) (lf 5973155865)) (node (lf 175926021586976) (lf 117653516222540) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 96767761055776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 125356808634426) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302214667) (lf 1022405085738827788) (lf 5302214667) (lf 5302214667)) (node (lf 16980517101) (lf 14899675192) (lf 16980517101) (lf 16980517101)) (lf 3375473))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (node (lf 11879669903) (lf 1080958476085788716) (lf 11879669903) (lf 11879669903)) (node (lf 12544308436063486623764) (lf 7674638245168773726220) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1024123)) (node (node (lf 11879456911) (lf 119852807847941) (lf 11879456911) (lf 11879456911)) (node (lf 855784546461073558) (lf 981884780365381686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195727) (lf 114359142055956) (lf 123710025195727) (lf 123710025195727)) (lf 3227927)) (node (node (lf 14698111115) (lf 1144040758250029158) (lf 14698111115) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 1035953265466703948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 7231952429390097743908) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539277)) (node (node (lf 10847144912192639614982) (lf 117661569302606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124496039062568972) (lf 15234875406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974511) (lf 1540200) (lf 1974511) (lf 1974511)) (lf 3391869))) (node (node (node (lf 1384593) (lf 1135001673023848492) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 1008908577555300404) (lf 3288702993) (lf 3288702993)) (node (lf 119311441649815) (lf 5903633721598635327502) (lf 119311441649815) (lf 119311441649815)) (lf 139104127525053)) (node (node (lf 12013707411) (lf 139646433067013) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1026922976333365306) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287299617) (lf 120958896750614) (lf 53332287299617) (lf 53332287299617)) (lf 3178789)) (node (node (lf 14832607393) (lf 139649520484396) (lf 14832607393) (lf 14832607393)) (node (lf 127008023060679) (lf 1144034160575987796) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 990888686185218086) (lf 909387) (lf 909387)) (lf 3211609)) (node (node (lf 7046897705) (lf 119861129461846) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 1022424878559035428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124990128) (lf 114362363281476) (lf 132507124990128) (lf 132507124990128)) (lf 131950455947269)))) (node (node (node (node (lf 1597573) (lf 1106004) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 138553766936676) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 124807723941956) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 13959495760) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 131950321729588) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 1026940568519524404) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210304249880) (lf 108861181181966) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 1135024762902249558) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 8855446063959214129210) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 990906277566218266) (lf 827491) (lf 827491)) (lf 3522869)) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 9298185957018279116896) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 990906279042613296) (lf 1941613) (lf 1941613)) (lf 3506533))) (node (node (node (lf 1155205) (lf 15436144742) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 5903624713299868942348) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 1140973581) (lf 927843786880041018) (lf 1140973581) (lf 1140973581)) (node (lf 93694038668630720082395158) (lf 8043618185729653817398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610245001371) (lf 87970862596116) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 14563877015) (lf 1080989262411497477) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 131948912214092) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 107762877497376) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 1022425976460066828) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 120959433932868) (lf 16980484269) (lf 16980484269)) (lf 3539313))) (node (node (node (lf 598041) (lf 94563100622853) (lf 598041) (lf 598041)) (node (lf 16040583345) (lf 8486484153190006341676) (lf 16040583345) (lf 16040583345)) (node (lf 48934106587159) (lf 12617613324) (lf 48934106587159) (lf 48934106587159)) (lf 2072827)) (node (node (lf 14026940557) (lf 123154362794060) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 8265123229802647207990) (lf 3825655849) (lf 3825655849)) (node (lf 140202833862863) (lf 14899380244) (lf 140202833862863) (lf 140202833862863)) (lf 3195163)) (node (node (lf 12684894363) (lf 100067101294636) (lf 12684894363) (lf 12684894363)) (node (lf 109964384813188) (lf 1144040757645852748) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243913) (lf 120958896865316) (lf 62129454243913) (lf 62129454243913)) (lf 3244369)) (node (node (lf 15503646887) (lf 126457662455886) (lf 15503646887) (lf 15503646887)) (node (lf 12322920481182758551566) (lf 1022425977131155478) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718415) (lf 118760007204926) (lf 17114718415) (lf 17114718415)) (lf 3506557))) (node (node (node (lf 1646761) (lf 1144008872412823596) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 119852807847988) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999917878962176198) (lf 82472901722126) (lf 999917878962176198) (lf 999917878962176198)) (lf 1139548160517701820)) (node (node (lf 14161207443) (lf 1008919575289135182) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 8265069188806141919290) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 990900779739562006) (lf 123710025212121) (lf 123710025212121)) (lf 3227943)) (node (node (lf 14832607373) (lf 13825065012) (lf 14832607373) (lf 14832607373)) (node (lf 7896134315035445444742) (lf 1144052852273938516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 972880884745830438) (lf 614443) (lf 614443)) (lf 3359067)) (node (node (lf 11879653541) (lf 131955757547606) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092016033906830) (lf 15235055652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506990543024) (lf 120959433244740) (lf 132506990543024) (lf 132506990543024)) (lf 425989)))) (node (node (node (node (lf 1597575) (lf 14630821978) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 139653412798566) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 13959454800) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1728691) (lf 14899970152) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 138546787024903) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1026943867054456884) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 122060555796494) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 17114325175) (lf 9298185936127558189114) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 10335617050) (lf 1892579) (lf 1892579)) (lf 3309881)) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 9372081019704308629600) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 14765391920) (lf 7584194605) (lf 7584194605)) (lf 3178857))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1008900880974053420) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 82472767504396) (lf 48933972369429) (lf 48933972369429)) (lf 7986798647)) (node (node (lf 2214731789) (lf 1026922978548154426) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 100061195894838) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 846767999343181844) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223)) (node (node (lf 14563942553) (lf 1135032459483644004) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 1080983764853276748) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 114359947362336) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 1368103) (lf 14630469708) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1022399588314824718) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 120960239239248) (lf 8523751535) (lf 8523751535)) (lf 3473779))) (node (node (node (lf 1253511) (lf 94563637493765) (lf 1253511) (lf 1253511)) (node (lf 855780697633505422) (lf 8486511174787770613804) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12618104419557713788998) (lf 7969885229540465754124) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 125353386082380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9371927874227233570870) (lf 12416639145) (lf 12416639145)) (node (lf 140202699579599) (lf 7969714098252183502870) (lf 140202699579599) (lf 140202699579599)) (lf 3178785)) (node (node (lf 12684845197) (lf 11543412780) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 7969885242734605287460) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424597)) (node (node (lf 3288670247) (lf 14362001492) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 15234973722) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913489) (lf 12751536190) (lf 62129856913489) (lf 62129856913489)) (lf 3408255))) (node (node (node (lf 1812045835) (lf 9060319284) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 131948912148532) (lf 16174686377) (lf 16174686377)) (node (lf 999917328870719638) (lf 7674566188674247294990) (lf 999917328870719638) (lf 999917328870719638)) (lf 14093884496544902529086)) (node (node (lf 1220629) (lf 1135020364855738446) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 981886979388637242) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179297) (lf 118757322850326) (lf 123710025179297) (lf 123710025179297)) (lf 3375405)) (node (node (lf 990895282853200012) (lf 15033172020) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8486466157489704943750) (lf 8412724223781565628506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 114360350015526) (lf 2056429) (lf 2056429)) (lf 3490139)) (node (node (lf 3020251171) (lf 125358956118106) (lf 3020251171) (lf 3020251171)) (node (lf 62128917192783) (lf 11811971120) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 936857581124190278) (lf 958515) (lf 958515)) (lf 12214902838))))))
set_option maxRecDepth 524288 in
private def p26442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e2e15482251f131c54382c7b50e093e1e6ac8cc5054a36927c2c3ad1c6d199632786649f0708b42ca4f818b9217ba7bfc42f09513c563318e9b9d363c523a9c7b50ea519a633487209ea311147a84f7d88ce18827bdc2a10c413de63f38ed49eef0aa43cac7950f6a1c527bac2011e213dce01b803b04fa082c1234f718f261f1c3814f6f85160b4c15c4e6b9cd618327b6c4d30a252ff60ee8bfc9e9b3d3402d4f6b849e09541814f6980b63d340524f678b9a10442f64f658b961a227b1c5c90a993d86732872e8eef1ddc3ee878509e13d7e74f83c89ebb12643224f5b8a3a18cc2994f5986263b623adc7b50f29150e2e185428d471f14351805a8dcf1d6c0c5872d0dcd1d5e3ab805a9eaf1e4c3e387d29eab04d403c476d8eda1b2e3e486ca9ea7128403c4f3b827a3cea3ddc7d10f761832352c6a500b53d0e0c58f430d9d3d467a881070edf1dbc361c7cb0d853d461c684969e9f016c04f8f4d9e7e1a827a5c0e3021d3a2e09b81128d5b3a2c3564f49882e01e238dc7c70e353d1e31687bd8f8e1ef430647718f8a1dc27a2c6df0d6f1f2435b4f438f8a1b8a7a0c7551e7f1f2c3564f3d827e3cee06c80789e5f3cbc6074f398282191a47dc36311f53cde35687cb0d99247648e891b00f13cd602d81ad0de21a82799c27d06190d7601e835c8d4b1a9408387ad0d8d3cc624b8e9580b63a543b947578d461f143ab4f2f8b0e17bc13e865d06193cb602482688de71f1437949439286251403c4f2b81a201e2719ce3306553ca60a080789e4f08041774f2584fa173c13246619c6e189c2b386609e470b3c16480f3026a0452768c6590bb23b42790c72b0e6a1e02730ce610eed3c7e06c81908ecf1f1c3b34f1d828207ec78dc0dd00f13c6639a872a8f3b1ed43ce4ea78caa0c5c7534f1786ea152a78ac7db0e4219fe328867f0c0a0baa789ce650f993c4632a83111d4d3c3e21784a69e1b03742118077050d3c2e3e887869d5714647554f098c6e170c33e4f0783ae098a782c0cf01653c0e2c6861b097d3c061b185429d93197471583011c5a0a7414f8ec88dab1f2436a4eff9d2a016a715c65d0b26085c10c8e2a8e3f1e0c38f469d8d3a1bfa3d4c5bf0cf915e63d485789dfb172c3434edd8b620ed476e4efb8b9e098277cc4c30cea184c25c4ef78c9e18e43404ec78cba187c14e829f1d8e130234bc6970f9d3bd61fe85e69d6f194c1d485a71d6d3bce10985949de3197418e85d90d193bbe3ee87768d0719443414eed86ea0dfa775c5c70d053ba63e787d10e611e2e31d86808d331a643c5411b81e6046a773c5bf1dcb18ec33e4ee389061182770c5a71db13b7e37f82269dbb17342ca4edb876e0ecc0164ed98ca2198476bcead1dab194431b85c30cfd151e28c85468aa7147c2e983750aa53b4e2d3866b8c4e19aa768c31d0d113b3e18f86888f4b1a743d285788eff1a643bf4ecd8ca23b2c33087338f9a1a743bb87db0e653b2e1d685c70ca217e42fe867d083e129a3bcc7d10ef13b261dd8ec7877200b2762c67d083f107c3bc4ec384e217923cdc79b0fc13b06290852300593afe31c867c9d7b1f543a5c7b50e953aee3e787d10f613ae671887ae9d6f1f7c34b87790fb61a743e686610bfa129a75ac5bf1d67194433f4eb184e2179a757c51d0c6a16cc29a4ead9d361f6a3cdc7c70f351e9e3d385789d570d8c2a347698f3a1ed43b44ea98af21df43da87a89d4f0a441754ea5884e117a33ec6510cf93a8e25383cd1d3f3a7c3bb4ea18fb63a7e3ee87469d3b1ddc74dc7dd0f993a662ea81d89d2f03ac0844e958f5a1a92749c33706f13a4601d81f1033606e2747c2c305c53a363618e8b8f961b82744c433097503be07880ef0c413a1e23286209d0b00e409c80789d07066c0da4e81833606da1f2ce810b2a196c0a9433d87ca0cf2740c65d041a165273dc20b1cf500060048001088a0d3a73fc04d03ea01e273ec5d9064111c623886209cf717541314e799a92178469f46f18f961bc273ac1f11ce939de09e81909ceb01340cd81d89ce70024001800100b60d9434f873f8f921cfa334c69d0f9a19a2738c20d049605841804e6f8cae16cc31a86729cdb39b433487cd0d3a1c843dc82eb0aea1832736c5650ad218341758e6b8f7a1f1c3924e6980da128a3d5c74d0af21a643d54e67884e120c22f4e658fba1c82731ce4f09e139863ee8784883f1a5c3ef4419883201c420f4e5f87f60e9c1e64e299c521302720c5170c5a16947204e5d85a60cb272dc77708520d3434e875d0895396632b85b7061618c43394e57890613c272ac51d0a65394e36787c50d751cce32885c7075a19f430184a68d371a6c3994e51873e1912727ce310f093936333856905d5392e32d843309b20ed425c4e498cb610cc26c83b50981390e31485a90cc538f63288e488e471944721869d0f9a38f439186970fbe392634086830bf2158c3314e3d85da17fc71e4e478fbe39163e887229c87194439087db05da18143404e41835614ba71fc3fb09e138f617785690cc538ee32887770ef21a7434b87cd0fbe19842b1867c9c7315e43ef87a78fa21e9a71bc6530852129a71ac337072e18cc1ac4e338e5e38c63ee87da9c5f16a43334e2d897e187c1804e2b897e38a621c843b00590dfe28f85d503ae154a19ec33d06fd389e0368073050d) (q (ReplayFast.packedGroup 6 0x407e0ce81b4a03b1d8c3eb501b866e0dda80ccfcf07f63f167e287d6a02f198c80acf1305d9404e2d184830c56109c1a6844b07921d2c3b050118c8a17441cd854aa01f063c28a500d899219c2805cd3f1a760f4c6415009888a335a803c779094d40161a7872d00b5400e2d986350ce140063dd87de9fff1dfc3764fe18b663f827fec34d1e453fee0798ff9826a044a7fbc20d06013fd60fd82e29fe7117c3b3877a9fe3078c3514fef84260bf27f6cfcb09553fae0d58e709b5f36bc6d04ea38b463a8a791cf231d053fa63ef87791d053f9e2d486628cc31de434b86609fcb0d3424184270c56112a7f1c1110d961a527f0c6351ca93f7e26486749fbb024c7824fdb812602ca7ecc5810ce13f5e2ec86869cc339842794fd588963f4e3b187969fa3131c3384fcf8b4e198a7b4c3b51ed13f362d38f911f973a743314fc9876a130c25c4fc78ea61df27e2c69909e13e462178f7f8752129a7b5c5d709ae1a1a7b4c4c509713d2e0fb81bc9e7718c43234f27875a129a791c44b0ebe1dea787c02902253c0607981129df30ea4255443788fa11dc21b81129d9f133421984b89d470d342944e8f8bae1a1a1f7c58907dd3a0e1d48e369ce318b47c84e4d805e3da2717c6531d4538b632e8e709c53193c73647dd8c9e39323e8cf0b1e45198632786608f97196c71447c980763a0a299c51d0a651f1e31e8f008f8b196c77c47c38cba38b22a2c5190a891f0632c8ece8f7f19747b547b980863d2a2a1c5190a851ed60fd8f3a8f6719447bf47ad8caa3c9a3d1c6531e1d1e863278e2e8f2704d4747478b8ca21e2a000c38d00011e460fc82e285df195417745298a2e14a2082c031020906b601981ac835f00cc0d74351806a0d421a7c035069d0d4e01a8352814700bc051409f805e027a050c02f0141029601780a48223010c088410f8086043a086c043021902ae02080aa815b010405640af808202ba0e4c0450391072e02281ca838f01140e341cf808a073a1aac03506a9073602281cc820f00c40834367808e0d9a1b4c04706d10d9602383648d03194434047018fa21c023c6c7d10f211ba63ee86e88d4f1f74353400f8f5a003a39dc7ad0e751be63d686f88d631eb435847598f5a1e82386c7ad0e191af63d686bc8e871eb43ac47418f5a1d0a349c7c50d251ce63e287388def1f1437b46cf8f8a1b3a362c7c50d891cd63e287408e2f1cd438b47098e6a1c223b5c78d0ed51d8e3c687628e9b1e343a645798f6a15e23c1c7b50f651aa63e386a88e271f1c389475f8f8e1d7a39ec7c70f251cb6396873c8eeb1cb43ba47458e5a1d1239bc7830f451c3e3c1870e8d231f2c34846fd8f961cda36bc7cb0dad1a3e3e4868e8deb1f2437a460d8f861832376c7c10c191bae3df860c8dd31ee430642098dfa08220ccc6ed03311aa637581988d4f1ba40cc405b8d52016a350c6a700b51a7e350805a8d2b1a7c02d400f8d2a003a349c693001d1a46348800e9f871f9c7594eeb8ca23baa175c65505d50bb632a82ec85e3195417846678c9e199a255c6530955129e32984a68953194c25444ad8ca612b2295c5170a5514b628b852c8a5f145c297409580920252745c04b1d153d9632c8f649e0b01247824f2f8cae3cba792c20b1e493bf632c8efc9d33013474c4e9780723a5a749c04f1d25046e025811a9f83171c75f4e898cb63a2219ec04f06793a060f88e8083b301340ec437b809e0dea1bcc04f06f10dde027837686fb013c1be468b8cb21a2a344c6590d111a1e32c86868d1b196434641b7807606da25ec65b097912ee32d84ba8607197418144c18cb6130225cc65b097112fe32d84be8ceb195c33a41a18a4606821a0c521068104560258114822f012c08b411980960462059c049016502a601b80a8821300e408441138096044a29ac51d0a6914de28e85368aa3147c2a8454f8a3e153a2a6c51f0a99152e28f854a836b00ec0da41bd807606f20dcc03b037106ee01d81ba86af00f41ab435b807a0d6a1acc03d06b10bf632e82fc85ff197417f43018cba0c02721c64f1c8514e628e85388cf3195c33c46778cae19da339c6570ce519c632b86709f6301247d84fab8c9e3eaa7d1c64f1f453c5601d8f149f7f16b47ad4f738b623dca781c65b1e0538d601e8e348d1f1a3c0074fbd89fe128a206c3d108193ee631080fd1f7108662c78219042e188421ac435086e00b27ddcd311b8613bc6e34fb98b1e3ee27a8c129006a3d427dcc58d01363b027dbcd311b4a0ca46c44fb5805200841de4fb3830605f404680a88a8b170c2a24fb181a20f6c04a4faf8c2219127d6c3d909d5025604a80b29ec7147c0eb8f629f57194c32a8b109f5318cc28e85350c8e07e47ca4fa78c6619127d2c5a5035608927d1c6530ca22e427d0c5cd1e2f147c78b433f867e3e7e027847c9f3b0e9c1fd83d69b5f36bc1948d4696fb18dc31c8b7c9f270b847c94d679c3e359c2938df48a6718cc72885329a4b34d42938d24867f11f423c833f06f13e6e28a8f53893e3d4a7ccc137026a19227cbc6151f2b1914323814105c53e4e16f80789ef30b7c3234f1580c200740dc4f0b80960134167472b8e561cd47bc46698c9e19a23e7cf0b0f9d1c863278f148d3b1a7439047db8fba1f6c76a4f918e220aa416886469f1f18942d086638c9e198a7c6c51f1ec5) (ReplayFast.packedGroup 6 0x45ce1ce8356a2e3021405550c5817243128b7c5b70c220c2c3395137885244da60ecc1d136e0c444d04c1d86260c544c54c1792e60c4c4c44bc981722f2260ac3c7018602925fec11d01c604325facc15182e0e2c60e4bed97da2ff45fa516d8d8e041a125c03b006e092a8b5c0bf22d301fc04f4bed83d2078c5f64c1587260e3c60a4bb9817e031c5dc51578736455a8b3c0e51ea145962bc872705e11db6087876d091d458e05b8efea2c302fc03f809f0d5b1ab40c551478a3a148c8a3515f9cca1c425f2c52717c9457608f810e97af011c0218bd6a2b70f8486a51598e6e1a828abc51f0a4211ac1bd515581ae108a8a9c0d70835451e0fc81b89d2b18d433c488d829e053401640f5808603d463b45499d2a123a132c57b0b06099207ac045191215241628c8f01ea011c64b8e9718da38d43198c951d2222346524bcf866e0d622a4c047192e152423a8ca2920f1cec3b9454981ea01146448ca5179e3274483807500ee045c01380eb0a920762483cbcf193a3294483914b022d241e07a8047192e00a4075837b0a9331b40238c97008a32242a48e350c66451c64a8c85088a149c4834bcf808e325c0228c89194a03d409b811701d638d4321863318da32546478e91111b32141528527111903d60228c89008e325c5e88bcf0c8a04dc23780f5058a191a8a8c3b507e5453e6468329191d453637086c30209452e09a864ca29307d40ec4e9782623a5a8a3ce910a9945162f585e90b293b1e30f8ec6a28718ec75941bd83f206f28a0c027037144fe35e86da9c7718e42178e3a8bef06ac82945f58bee15ec2fa47c78a321f1a89ec133022944ee74e84aca273198c74e8f26a26f1ddc793513585161904374513389b61a32898c135023144be3ea87830bc53b1e26083bb1d8d44b62198476a0130e9c1ea4dfb9bf6402470e512b9c623c22894cf191f853a262668e88a24f15542de8ec28e1707b4060809f04ee3cfc38551259d6615c4175512384e2089217ec29705f93b0e2cf8ec2a2430f241fc85eca23f17242f646eb8af21baa829d0c70516414a88ec75b0ef9446e3a687969ca339441ae511989a21a1a88bc5bf0626434288ac3631f821f8c3a983d49ec33d84195511384e20caa888c5bf0b3a10142f1510f84020baa3c6c78d0f61443609f910b81b60642884c5550a51441e75c867ca20b14fc71151039d72178a35fc419084603441fb40f5822e002e07b80f50c41001e005800707a602b41b287450d7d44062ea82608dcf440434a429d818e1b9c2044217853a085c18046fb8e8a1bea880c6cb02190fd63a286d287df0fbc1fa46ef8d421c3c13b455789de38720e4c1e3008a00cc0ca855703921bd437786950ab206b235ac34f0e5a1ad287fc07700ea0b8a87ec0dd084543ee03b8073094543e635780a09e6b178471245578066155c2aa8f34a1ef01f405186ab0d6e02aa87ac3890d4543ce2cd90f18c52198a877c5d503ae1532876c46b0945430e06590c281f303e431050eb81c6041a874c5030945439e3198534a1cb0b0431047358e6a1aec05650e381ca041a870c3dd08ea0dda86fc0e3020e1b0436587b8a1b301f486c50dd9e7e1ae2854c1052152043a86cc0ad21b21ae286dc0e70296043c36786d8a1b33cfc05050d780fe027c0a586d50d55435604580cb016519fe7188e650cfd1cbe398872f1c8a38c433f50d38c3a0b32868c655219a433e2bc87270fc619fa866c6010c12432e75990c99c8e0baa863c28b05a60aa273bc0d91ced431608f90b901ce1aec367810ea187022c05450c1886611e285fc5631d6542f630282eaa177039c08650b9810a02b265dc031006a00cc65d50b78586046285ac6a10e6e1582859c237036d42c63128ed888c70d7c231509d852e4272857c427089d42b60998118a1570414854c6c30d99429e145905ea14b07a477f50a38c4e3f9a836c5a320d9428635886c6a13f0a34176509d8632426e1098302a1330ea41e750979dfe1dcc24950958c621912849c21905f9424614b831920c9423e31c8680a11b075c167508b8b4e199a844c0f30229421e301856f094d0aee169828b057541961099064a10b083418282fca1071f943eb8e3ca1032be41fd8af0a0ff0c6c344507d8b6e19ca83dc4810c893c5e2e98f16a0f306ac316852aa0ef3bac57c50758c4e19923e0c5d90f81417682e82f08493082c124507384161652838c1ab055141be21484a8a0db0d3429742f985f2188276dcedb0b2941ae3318ead0d0141a610c8300a0cf15cc25350658606058c17e5063851618a482f4b7b8c7e19045bd50618262044a82fc5190c7e1ef282ec5770955416e3148664a0b31ba43e64ee3884e3b8a5b5c42f08522daa82bc29105d9415609b8118a0a71c5c30650518bb21a22827c56b0cf93fde1828ff6848309042ca504d8266044a825c5b50a7141263138fcf1d3a3a0a764c1511d91411e2db830b0cf14116213844aa08718e424186811c9e13ca820c2f7064140fe10682fca07b189c24186650f9e13ca3abc757081540ee3128662a05310a481450398c4240de19d8356a06b17443434e3b9c76129c2b3856f2067198c756867ca06318bc3de50298c4e198471d84a70fbe40a2817c663205b158c33e502b9c62129c814c56f0cf9409e1af854aa04b1dfc25450239d5a198a810c5d50a95))) (q (q (ReplayFast.packedGroup 6 0xc401a8450a53f146431e86e8a53b17042f2527d8a3249f291bc299246d4a6e1da84cf09794a66014802b1ef54a5e10a821100594a561fe91f29fa73f4c2974e6b8caa0a447ba86411cd5177e1a6862b0a2e0ea42ce875b0e9615e475185df07914a4e2228d40a5230c4482b528f801e1b42946d11b21311bb622587630dd94a2e2198620a25b133489652898b8a1e9214dc29b00594a1e0a182f0a463176c1da84cf2466084491852818b824a02942c5db076a1652941c1431d114a061fe85e29ec33d84887527fa18605ea93ec63d0f7949ee2e8854ca4f303b4084527782060aaa93ac129239949ce90c80f90b2a08540a9468d8bb20c7c34643c18782179a938c02902a549be1d383cea4db0354054526b8b5615e219cc339077949a614b90849deb170477a509b863a426a931c62b069a498c933c429075212b2932c6e90f1d498e88e852ea4c30ce41ad525f873e0d6292ec18301aa3eca92dc77d1d053fbe18c8fee8a6b395429a8356a4b30ce41ab5257834649563199021237614da929c13b021149460fb9244a49f16642aa91270f1a41e2926c1d7220148c691884b8a49710a4256524984c23c141344e8b9d1611fa796c04d1e5914d603b81b50a69089e2cf8226a48f194c21487baa48b033c14350079d7e10bc80387dea48716c42f95241826a0452559cab306260c445684ab3960a0c54559523f89aa3f5a91ec5cf04fa48ee2d885eea47318ec7188e651d6615c47885237842207540d0452b8b4218942955235898a48ce919888d097612f421d83bb005948ce21c83b9097148c630d8594a45f16c4122c20d0489459632a9164a45b1664914869d221d48ae2df8271231948a60d582012245489e33187cd1cca0c4c31d8f110ae2408a90ac7cd0ae24852912c20b0b6216527f6c3a91fd91f1633b85810f89488e38487d8a443193428485f4a047408c7594f49882a3d22887c28d221d487e00786db029541a632e9068a12719748494e398ca238e290cc5912431450e2cd91429d1b049474642198cba0862717c3a91c5d3a9e31d8ea686a70e1c1a950458c4e41127a1c0e71e85475607391d4a43b047c0c54007817a001a88ac5c7222943362b590cc9e4710a47914ffd8c563ff2115c1270455475e05e91d6a32f02f48cb51898246462290dc11f22c1436609281068a3702dc86c41998a360662354c51b0d511a9e28d86a6920f035448351a38262468a3e4c4fd0f9144a609c81088f8f17143e350e18b5a447a85bc39921c142ce0fb90b2a03704d485b4fc9899e3f222a2c6370a891ee608e87b88a8718dc2a140f5808203d25e7c397179d3cbe1cb901a8aff15fc7974e93872e3a4a740c03b1d013a9e18b91291d4d38e628c8e391da9486607c809902a5450e8119142891f04a4247424984fa092290bc30b0ced485673282eaa4273efc908c5c92376152a907c41f1d65432e2b1856921953ca60fd8f28920f07dc11b8286892307dc0da435382460cd422d8353120e124a246c7bb0e320ae202bc48d00ae1242906c39907ba0df2905c5db21a901c603b80710b9e0a1a904c365001202b2903c0d107c23f6a902c49908f9480e2ed83f0a40304bc3514739806a1ce43518005069d47fe2c5859307ed47f606b80a8a3f711ac27151f987c247de068841aa3eb169c1d483c8a3e70e9c1e451c19d76179a1bcc39906f1099e85c80e72381097e133858b04bd47c628c85bd0f4947be318867485ff084c17f51ed89aa135c4e74e958b663a528f5c4bd097e10cc27451e98eb614ba7f7c2971fdd44262cc9108a3cf10cc26d84b8a1d7047487551e588ea04528f1c1350586044a057c6b7015d03ee79f91b481f303ec07c51e180fa02dc05051df832a071a8eec03507163bfa8edc3d1217147661cd8078a3af02148cb51d580fe00bc063811f00861a5434f86cb0daa3cfc086810f029605248b580a1085e3dd4790cf211efd474e32180ee8d5b1ab405051d187320f7c1bb51cf87d243528e6ceff0ee612528e5c74500b545ce0149172a3933bfc8e3c6e50315470e06891c287b70f6c86a4fbd873604fc2358fbca38b0e7c1ab4f4d80fe030c7a691b6a3870f7c05943f582220fd41b451c19ca604328dfc1d91d333a642a5514da29a062a8dec07d015546ee19b839706ad46e61cf84a2a36f030c1e380a0a36b01fc05051b389be464a8d8c38506c93d0e08f8f43021d46be09f80cd032146b60fa82e2a35701f405b80aca35316b42f751a7801604528d2c39b06ed468e0758114857f0afc310484b909e212c03c50f5808e43d28d0c013003601e28cfc011003201e28cec0db0835466e09290e2a333023c048859487c711b41f147c9874204dc23684a283e307c43e4519787a602b2352c0310d494656018812907221a921f1c13721110f6e1ed83e30b29464e2eb868ca323137c778467f8626080433f518f89be3a3a8c6c63b062a0b4c7198eb286770cec1ad4f678b5a3d9a8c5c24f04b216528c4c45b021d461e06b8091015108ae07282a50209088e11185690455461609b846d0229460e01581b8a30300cc0918043072a42923b7c11f01ce3d0c086448f820e1dbc247447388e603dc08a517f81e63a2a8bec3e906ed39a60388e68a2f707e429a517987d23f6a86fc11d21bd3a360c58e8d020d45de1cb83e9203545d601a838d1dfd) (ReplayFast.packedGroup 6 0x11440f48393018604a42af528d869a4a348364e8b8c263a2c23b4f5f8b320d341d48e83080a3d7a9d8c63920514ebe2df86829caf0ffc33587cf1cad4eb62aa934aa27310a489c52278c76489a9d5c59b0cd54ea69338e9d1da54e9e02380450a8d4e962e591189ed3133c7b453a386263acc9d0cead20e9483e2e3867c8f67483c3d9538b875a4e2a8acc63322b1087e10f83cea0270fec1d39012a2b3172c9ca455fa2b2157a9cfc63120194e76741911d20d94e6e1cd837aa733169c30185f91f963dfa9cbceb721061a043bf86031efd4e562d691a91f4e14cc2f68f1d9e3a191a9c9c0d9050d43ae85090eaa72303cc9c7c09302a54e361e98cfca717171c80353898b7e401a7e8c5af0c623f429c3c2711de94e16145862f0f752ad627283ec95632ac478b8ab4a70718c433853818c8611a4310537f9b3633042228d8ea6fb0354143537b9d460d349464fff8ca63e442178ffe9c5719e42638e2aa6f3003c36d8148a653390c0d593290fa54dde05e8c80a6eb10bc79353738f1213c29b8c1a31d5d4dbe3c18726a6db038c35252afa55e3dd29b5c3a90af14da67228f74a6cf10bc73653659d5e07c42a652df9c8a1a5c78885690cc53bce32e8ef2a50b0e3c95c51eda3da4b7a860c65b2509001e1c28006a0db18ac83645478c6e151a83cc4cd21813a8e3158ea28f87169483c4679898e0c240a883010c2a19e43e15165874e45927bbc5a520f206ac7bb5363824a1a929b0c5a326a94d7626884c326ba12e49afc58922314d762bd9118a42f0e8420d50678b6e485a2b2c42920ce198c2b285670f7a1dec71b535b89aa1a1c73e868aa6a301d49a851658b8245929acc4c920054d5e214842716f14b362d992cca3cf4b8c2c484c723cd4d561a691f2a6a71f543a591f28d3b1a7417547ab874e1eaa8f9c3fb23e519e62c08678a6a301b420e534f8f0e13c29a6c5c107fe178a9a5c5bd0bc54d2604290da8227002c089534786863f82854c11d21514d1626a8efca153038c8544ef58b3a3bd280ad0150cc94d0e2e683f0a6830fe42f8533f87fe179a947c4050b3a179a804c3fb201107160e2928e9db7173476d476d82461db215ec04500860af299ec5a515492cae1ff840516554cd62028a72a5df4cd43f250738cae41ca7f4cfe91d653f669778fd88f8b130c3e2533b872a1a8a99cc5cf04c54cde2c98262a66b1a6471f4fd98b8e3aca25dc4bb097a184c7ec522785220c5c91353338416098a998c5810b1217ba1b7c5c906de152a376c517069a1bb2098c5bf0b8e276208bc131022d4cbe8659022a17f10a485f50738bb641ca5c9cb93069a2d1a25cc4b90ce14c9600d93248cd319a4175532d87fa384a85fd0bf0aca15ac811532b8c26160425f53298e260aa2993c59b0cc54c9602f8108a39707ec74250598a2e41647c74e559caa46ec81044b98c2612e28d8d1cb23614c8e1008ea6a04f0e9c81383d4a0cf1f4c3e687bd1dde419a8a1c5bf22854c0e1849302a4d7195410083a724d542fe32787bb0f7a1f7c3e990be9d7f16fc75f52f58ca619f43f092f50fbd4c867b88fa4a63f0a34156515f851a08040d582f122be0ab298ec59f0b3a28fa98dc7bd26331dec25353178ca214642e186eaa62b39943c753139c8a443a988c6890d16175c27150bfa17e198a892ce311cca4492177c57105dd4c3e0ea9248a513146494445478b86151a986c28d20b243c2550c0cd01652a0e5418a78853705447fb429985320a6a391c3130e452a0e55083fd15054c2e33f86fea61316bc33852c19c8a4b043d344c18972058c260530789b61a32981c4c70cea184c30a9302a60b10cc26d84c0a607054426383010b2612fa980c1511c91464e26e9192a5ff39948874e398b8638e297ecfe90d013b167628e82a243168c1a683a90b9616bc741877d0e96448297dc35d073a17b297cc77f1d054bde66a8e1b088a37e297ac7bd0ef2419a306c6510c19489e86592269d63167c75852e18caa391497044399e0610e425f52f382a24272978c5bf0b36408a975d2eb13594bbe20f8f26a5db1c94976460da19a18343de8f1925db1f8489250cd8aea4332975c31314213bce2e78ef2a5d3371c6dd8445198948962e79224a5cf35146d683291b3d4b9632c85d91de53a3e26e8e8e9c57054471552e389b61a1a17dc2fb0b294b8696087baa52f109c7364439887210ec94b8594a5bf274c26f89f0a5bb0e741ae52db869a2c5296cc5a7168939867308f84a547038c08e92a2a5af0c247f752d5827e064228dc3ff0a354b4e2e8854aa0e716dc8b79072a5a30e7c1ae47ab8f5647ca967c3fb0eee3a0a966c03d007614e27fec4291ff94b2e28c85c5075a15e2736c64f06220a443208e6ca55b0a4431392aca5930e548e652c78692100c1e452c58c4e193c961c42724f94b062ba860905d51ace16e86b301414ab621392aca57f43bc50f52bd8d1e1aaa95dd0c70656068c1358246a183126486044098726102295cc52706a11026061840901414ade319864aa56b0e4c35152b38c2612fa38fc34d23e51ace38f86b2a5630a5c18c9084a55f3c4c7f352ad8c8238a2955c2d305554aa6026804f0a9d4a9e36b8148a2270ea41e644099e821022774cfe71dd2444a952c4c502a23a227a2cf4503151ab603f80bf0d594a8e855810ca29b0394092914ca543)) (q (ReplayFast.packedGroup 6 0x16a472186290fa63b6438d893327de06fc7c64e5780864db26a1c5bf1d86349675c8ee6996b21b47c6886a984f0c548a14c1b915e43bc7848946980f16fc2cd90329017202c4344c01841616dc1234bfb9186092c4364bf3854611425e4c4451be92ee61d490069247010c7f147d1a13a0a5c77681d70fa120ee30187a8905b10148974827a1de207e78489329033145c7a3480b9ee624e2402c59b0ccd005e2d38fec80272f2440a80131da2201200ac1631c91004e03385d90026446403587c125c61a24251830f002e005221ec627252d005600a8842802f019c034863105c61922009ced10f82004c31386650f9a3bbc732881f0852129c2bb8bf31009004e00987c100d2005c49186311f29005e4218017177220b47af880a802f00f441d88431f7e20b4890880a8027004c41385d90d120c3c76887c1247e201400ac7ff255a2062009ced10f8219640098015002e209c421923f0c62403421e8f7a97e73c443ff4bcd8b36395a5e5cd35252632d25e4c06700ca01a4035884a978f34946a14bc5a5461182183c3631d49092e183824a97870e9483946698b5219a25e0c07d016e43748de47c3a6421f0a419d0ef10652efe01d803d0a6f18cc29b4bbb869a39025dcc63525992ede395910e976b0c2c125c20b0b6e092a5d9c04d0096187c1674bb1809a01242c9858904d12eae017804122c52b867848ead2779022e09f80b50321015602a80bf176a015405f8c0101722eac1298bb317722eec5f98bb70a7e3064a0c8bb10a4e147428f8a1280ab031c02a8c01179250c460340559f5e02e40458bfb178e30646008bcd0a4614748598bc10a4e00dc05a851f07422f2c5df8055178614fc49a8f2921a62f141598ae0979702e404587c91795015602693151e52434a029c05300aa512a5fdc0b901162fec1ee8bca97e70f7c5fd408b811630045f98f0497f7147c290837897e73004291851d21660f841ef8c0104a6306428e851f17f62fcc60d8c270a4e14fc509544ba896043a1b2c33506c9512e368874106c930060628c00a14342848da5449870a3bfa5fcc3891dfd03ee07d869e97af2fe45f88bd6a88f0394352454988b615225fcc047008a2fe2a22cf4522e12f260638bc88edb039c3b6544389fe4b529b6c11d26d951060998190a4030e1c9004bf1858a2fc2a08c42708a13066a088c18a87f1adc8eb541b985a506c6104e539ca61ee286ed0dd013d44fe89f814a86f70e6c1bd46d3821e1b4c3ba8494a87b02fc7a1543b8096013c23d543981d64612a1bcf3f22d150d636086b7286702e48b8542781ca509aa18c239218550be27e84a2a85b11543dc542b816e46f2a14c04503c61a7aa13c125020950760f082b3038d505e18889b6a62b147c29181f303b12fa65f49414a2930a44334c2010cd12fa6a088be897e3147c291914897d3451c5f44bef985a30642938bf697d314746168c19283a2fda5f2cbe517d12f865d2941715592f763e19315221d2f6e5f88bb1078e2fba5d7cbaf17c608845f04bad97b62f741108baca84b0c0c18654238b0a15f42f7510d8a1244321bdc51f0a4211bc1bd5421a0ca0c32869c61d059609448694be597ca2f827ffc63d1ffd3c0e29185211e0540362be86112019507e14682a88a37101428d4f03911a3c0aa0ec5271431506e2f08c00a8331474291823503ee06daa0bc1ab14c91a76100828d06520c9434e8fa4a82b18443235413851a18b410081ab1f4a3e2415454118a3a14841ad540f87421082a06c4992129502e2c1858b0bdd502626a868a9e570e8479554078b363b322a3cf090f36151aa02c637241d500e6a28e1b09de384aa00cd9f1bb60c9c6a253ff8c863a1a9fec5b521cd4fee14c8620993f384464f83d31c094fe670a8e0b07a6328a9fac43327d949d61da9274a69f4fd49a753f79e1226c29fac7790d2e3dfc2fe8fcea7e7018c02f84a28ba3174495453f18b9a16041ec85eca7df18ec18a8f6ea7db012c027847ea7d70544262929aa7d3116c68353e7864e36ca830c0eb20c1476602791d8a76b08049da46ed8c561bb2899d3050b1244ca844c1352111330e6db8cc3088a37129f2c7df1c8a4f8e189910e891b0a2c31782d3091949d62eb83f69d5718f47555031884e18e43064e29885240c2304c0c324e9181e30385fb0c02182471453e19da63d5c836472184020c4c39093e10bfe43229f0ceb30bf21c8281dc5a320754f7e3bf87e50f023c649e04eab8b8a3aaa9eec3ad095542c62d090b0a517196c94553db8f3a151a2b1c60b0bfa15c42b18668a7b3182c30185fd265f0c4c90ad0cb265e485433153b58a2e4ed29ebc9951f0a263a124c5b104914f562d09138a7934f2475153d38bda17bc06e841aa7a3131476753cf89aa1a1a9e6c31320454f2e1a68ed3203a41129e4cf571da54f1e2e683eca78b08a40608224a0573bbc815520f9f0a107c9074ad5a1de2b529e1c3150f154f0618990bca77f3ab434153bd8b4219aa857c483215d087e2bb821ea77738dc3bf9082a17b1a0c340857121791eae1a687aaa76b0d342d193b480eb01d40c853b7884e4eda359c0bf030e1aca9dcc429069a1142855c0e3023a42aa9dbc4830895433e32885c7074e433a9dac3fb0f554ece1d484290b460d343288517273a3a0c7fe877d0ef61d6c3a585790ebe3a8c1e783c90b86) (ReplayFast.packedGroup 6 0x19f441b85bb25512efe0bd8bb580ba006418580a895ef15ec2c083f0928f211c49cc80b107d246e48d882b003e018c408882f101e0d641fd8817069a37aa23dc61308f5246e408880f1056251c49c891b09d21fec3149019090225224a3c947108d2526027804b1291254611a81b4929310cc23d4947803e018c1ab8fe09273139c49c493b80be01740c849399022246e0278049193d243e741911d1d4523ae91e81f091cf0fac1f3859491c311b482a4473826a11cc872811291b70a1c10d90f6918b0e2443740fb805e03ea461c0b9288922fe35e8741241122c60fc9141225122be01780b70d2922b698884e48917011c24584832361229605f91b4913b0e2c1c98de4912f00c40178c36912317043a983fd204d222e1d385c107a921ee5b9828d0f8608045b981ab0b4a21ec44587150e0a0894914826b16ea16bc2e785ee91170a345b9862d055222161688f3a90f72dcc2d28b77121e43c4100828d035618b42d287d50fa61f343ad87050e2639947208225278a507c15682f1071e07ac09394468f8718b410087c31eee0c8c5ee434f871a0d3a43cc13505c521be01990a490db048c0874215842a02c404d4453880a0ff457b444d88a617f4226486b8ace199a430c01110c121960088f1c90c33ca432348598baa15340f8925490ab16b487348538022012c7aa48518c4e3f2c9254843806a0f1c1c5900490671f5433348278af61a2240fc1631b3d205688787ff8356399473845e58c5a41c229bd3611d3e3e1215fc2bf1f2e1882246c5af0b9617ba1fac3ad1d523e12125c6311fbd01ae18480698b5e18c433940678c7240ca032c5c90a9500f6145881880733ab49934037869a3d1a009c31504e238cc7734011902a004c32885370a2e18ac0358037007a019c428886f0022214c31d83150516131c4328429248e12343ef81bf1dce3b5465a401180d6019c42888150a6e18ac0098065002201a401c828710da0fd442a8313051a4ebc81887df10c2391417581fd049621ac2ea81d71dda02cc131424b80d6019c01c886d00260fd442a8313275e1f7c29b803d10de00dc40a862b0a2e18dc12543f580ce01ac01e92d710dd00e6035803d00ce21bc01b88150a6e18ac28b801300723d8c3ef886b0c6e092c8488854849721441469247098e2192033c03d176a210a01ec06b102a14dc31580130b423e3c3e987cd0e3638c401e806704963b9c3ff424b802622bc31d831520d5019e3e68e3100263c24419403d802617747b988510072214c18a93ef216206fc65a40399ee61794009403780d6205429b801300ce00e401e8069006e0fd47b9824b10a20d349f08ed319921f341528e311b4e0b8c2f2cf631e1221aa1fac537006e01ac1fa8537102a00f41a68df887eb0fd4009887b11ce155487988e10f9a43bc7188ee711490fd62d088150c56004c9e486630f9a38c412588e71dce229487783f484973dcc42c403b8b7e179201bc8430c6200dc03490ef1f2900de035803710d62ed44a4403780d600dc4288bb5113900de12580130c6e01ac40f88150a6e18ac01c803712a223142cc855506260a3430692ed0e7a14a42208cd2806f004c2e1806b0a6e205401b803b1e121f8c3ad8783104e16642aa8ea30bca09ac6008858904f2ed4436424b80d6207c29b806700d20b9441382e3110a092c5fd887910a522164a888b110f315541698daa904f004c29b88151e121f8c3ad92d712a2155475188ea903f3dcc437880b8b5e4e0a035c537102a004c40581ab103e209c1578f6300d621e44a48f090fc61d6c83688ea90f33d8c0d588150026390c9f087cd1c620fd678488e080d720540098067007200ec01e806b0cae18c42d793831aba32f45fb8d6d06960d1c22281030202359427b84a308aa11ac2368e871ac2339414483f5225639c2413c537101606ac40a862b0a2e019c03482e3104e229440a803b007a0d346ae4827902a004c3288039007600f443c481f901614dc0d5881f104d21e631d82d320a632e42208d4e904f06ac40a862b0026209c4578315218e1e2c7188710904f205441390a312a2004c87789471e124f9496b88c290d3084c18c924c904f06ac40a862b00261f4c3e687131c62431c60d481f8436019401d80690bba09c41438d4c9017086c29b806500d2202c143889704e221ec40a803d069a363a405c80b113a20542d79383104e207c3ef877910f63a0c2638884904f202c44e863100d23e52405c537102a18ac0098fe70f9a38c44058897103e4f0c43c481f80263d8c7848890901720543158fe70f9a38c43ea87830026449c773889121de21e229bc03b007a202c29b888a9017207c5df88691016209c5da893a904f004c87987cd1c623b9c413481f807600f429b881f1276004c45687b11c8a4f8c45f88db2606246a46dc8ad0f621de440a84291efe236a456cbbf11b6207c5df893b115a18c440a801300ce0194034806b270619cc18484c7117e24742148933a7be3dfa456c5970b5e236c10d801300ca00dc01e8069050e24e42df82710bce363c1e38c50903f00ec01e881f115a18cc7f68538915b207c72187cd1c62004c49c922b104f209c456481f9c861f347188013007a3efc49988ad1ec6207a7f6c65f043600ec01e85370b713f8e2df8ec29ef70c5c8a44f479c863d5c7204ea58c564eca499c013062a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad68db83c70d69239628e86330c41236681288669193427431b88c902a228044f388e5143a0c2446c48e58c6e050c2fc86031066271246cc24b14162714466d2f910cd232631c8637052e0c3c78588c90c6227d41848f76919318dc84e8fef11920c144b448c98c6e28742fc8fe70f9a3bbc0a18151140241bc4f348c190ce1a04341877f210d22f683d8ffc917700c409280c50d2922e609d91b8915702dc7a2942a8ae718ec433877f0ca210a4253856f0ae63acc9c287de90cf1f9434087e510ce1a0a440c6330c8d219e3f293af2106219c31d899d0fca3b549d7908310ce286c2e38639110122261cc83df23ed219e3f286831156219c3f285c70d021e2c31c8888915722ac43387e51daa1e2c57148ab8fca3bac45588670fca3b547b18b66915722ac15788670fca22e48478ad4917322ac43387e516fa1a02455c8670fca3b547d08a1c90cf219c40548958c623e0488f92a90c8a21961d0886490cf13b425288670995222656a8fa11ec62b2a433c88910ce01a2444c7e5275e3b5450d8eeb0d021e2c31c899d110327dc77689d88fdb3e047b187ed1f29219e44a83d10fca3b5439490bd0d021e2c31c888107a24ebc76a8a1b1112219a44ac7e5275e1ca444a8889217a41da44ac7e51daa1ca485e8eeb0d021e2c31c8881911222044d8488989da1294441c309099522067b18ab090cf2be455d8eed1611218e10085bf04e24c2c113485f979e0cec968847690af4a9c35c4833875244ec7e74813a33202a23f6c1f31f191a7631681ab0d3a504ca0f832725fe1c423cbc5ad0be119e6329936a8a5b18a483843cb879614b433c470789323e9a296c8130e0e14b446c85a10c4a3cac3cb876320b22322383c52d119223943f6870710aa3e9c42b90bf03663cf2409c52d102520c6017803304e2088a409c8c90c4e416480e93268fdf4d4428647dd882e403a3a7c3131d661f7c72286970cca17fc3ee467990260f2c4198627006a00c43f790750fa61d7c22692a128221204212883127b219e4489923f124d19e62628f690cf23a4c89688cd0e9e23d23f7c627006a00c442f94110ebe1fba42fc883254a2202419c6270fde00cc0189026906322ec45c84c5093244b48dd86788fdf1f4c83a47998fa6198a3a7c5a7200a1d3675e86628e13189c82c47078c4e416480e90a28cf300d462d8db68a5b169c4199072879720c442083cb0a5a00bc019939f0b6e16cc42b88671a9a41b4431878f26ba38c478488728a5b0f2c42f85b7273d0f2e869867911924d64485802f006609c411187030dfe1c1c39e874d0a5a0f2c71885bd11f23dac4a08ee70cfe22ac96b88bc8cf3434c33c88e504e200bc019803504461c0c39e90b326b2236233cc02f006600d42d5867921321d243a7875f0e124164317822304e2225233cc02f0066222433c906d0f321c24111827112421fbc71588c08cf313249c185832006246433c88bc911316ac0178033040208a438186ff0e0e1cf4732874d20da4d6448c893709860f2c44450dd862a3f62869c4c9101531760178033006a35744838c5ca17f105c14285f48a5b166429650b38c5644223e3c3151da90f2e0178035074e16741fe83ca8f371f1c3cd8fc0a14b4cdc901509381de494a839c02f006a4262838c03300624c7a444c88911f20a34943929a8a5b00cc01a85550a59316e01780350062316c0b88cc8a0d3446c720505988524a827c4c2ad1f1208a2813c75f0e264a8430582ac9eaf16847c78f571e554016017803524dd20ce3a588329e5700cc01a86250a5d00460088f2a9e0700447814fed802247627efc01127f53b260088ec89f9700448ac4fb980224e52715c0111c553b6e0088eda8533004414c4439802210e27d9c01124693e6e008925c9f2f00449184f93802248ca7a4c0111e913ca60088f28911b00444464ec780223b1a7bdc01120d13dde0089092886b004421a4219802208627b9c0111f653d560088fb89ea700447cd4f4780223e4a79ec0111ea53c760088f3c8f6b00443da4ec180223b023e5c0110f9539fe0088e7e805b00440164079802201e22a4c1230a912db65b686251f99026604c83bc8f77145c316828b0f753c6e2b48571277e198a754d3bf264d39c600883a11e351596327856497f7011c5fd4e298ca638a2719c5a91ef537ae02392008e3f168c38f4de58c564f5210fc569043d1ece31c87b29b4f18a49944d6d8c4e44e2669c62519a5231602388c491170ff44454d65862a505a6b0c62b2771353e2d1937a9a9b168c9464d3d8b46498a082c11d02090d961c18364842b0edc10a47d186321f4268bc1dd23bd33ee26e927499cb136c9fa4cd38c9e416265ec627217d32e631b9316996b18b48af4c9f8b3e448a2efc6530bbd30de18a92389837163490c48438b3a4a52082c0e302091ce61e387390d5e02840018009108530061628ff897f7031ca24408f81ae49b48c38287011e45125eec3c71149251e69883251b49246e34b8e45051a43c42b482ea859318e499740f7859e0b2407b92408aeb15dc2ba8653085238a498c45bb8092013c48d83ef0b7613940278049109f0ed490145bb909e0124027891b15ee0f44725882b101e208c4a38847273216ea4a3c45500be017400d80190092012c32f8677128e06442028cfb193234f48628d170612054a2ddceb71e12) (ReplayFast.packedGroup 6 0x26c26884d709fe13f427b849f080602bc0bd88bb8c6203545da8860815f4e0c2bd85b70b06400c250817b21aa02740578d971b521f048d68262815f02bc6cf85e104e2259c4b18d4f12b5100e04d84f709fe17742018c8702f6430c8934403813613dc27e82599c26367c2f08e22815f27341fe89ba8137177487d8e6901363a3c057828725aa0c2c2658c86815f43ec04d8e8f015e132c31887c11f2902be04d85dd1cd2471ca0d83d10cb24b540bd8259015e384a12cd0c30486082c47340af8806367c6a280f51942346c66a827311760214057409b9cd243ec9f985dd09c644fc25791df04b205dc32c8287047608b43e085d90136415407ec0fd0b29477e89f816f0bba10640bb91b109c612946198d99199e346463280e504e2435a89fc5dd1cd243ec7c1913f190e0a1a89fc4e31f0612942ee84191cf22c140bd90d52362326c0428ccf01ca44fca1951dd819e218273cce791a5d47668a88c1b07e5471e1d08422812f098c04b858f01f146f604680a8a37312c42654cf7808633da07ec61d0c3603f208bc0eb022d46c688f914107fa274a8ccd19909624b540bc5199a5aa060a639c04318e537868958de12391458e1cf9258a2bf35c467386a2a2af0e7c81b4f839cd24b5264cc23b1f05318e6318bc1193140768ab901c996308bc11e859496572cac5b18b2b07fa2d12654cca9196109061cd837c846308c412051598a2e14645d15149a342467c0a94dff8bb2098a6dacd551b82149c6da4de1871e0e246f0421d843a2f02643c17b047205f2623c125288d010602380450082321a61cc031006a00bc61c4c339866311a66ecdff070637b2639c04718e532c666e8ca7024232c28a0d11f13813b069b782f09507177454183ff266935a626d8152986703146194c47986603240608c4697cb00949384baf97ca2ebc4b3489d870a22726a8cd5103ce07bc6b44403880e100c4e040fd81fa3b0289dc521253144e60638043023e47748e3512f84e22592638c04318e144ae063818b0dc61b943518bfb1139339e0218ce6995304946544b6784e22f02291c0b5084630ca0ddcb670376148c3104e939386101450448af915e1adc8d54ce7808e01146734c71808a01046384dab9d262d126a8cd5103d236aa637c04318dd31d60208c74a24f08e49be830d0bb207cc109831d04d1448e0669440812f025c0a94c6f808231ba88dc0c7223533760938125023a3372785c0491e1534a66868c5117ba363a63fd19f0151146e28d88aa989f0654a0e42dd85660b72621cc431c2e0e247004c4387260e147064c33986602fc0638c4e9867310c0618d28986330c463e80b7188530be6198c2f18fd447e20283ff137130be06180bd185d31fe62380b718fd30ce05f80c7017230ca88ec0b91e8532a6095811f1951446e05c8c9a986302fc05c8c30a22b06340c78078a1ef17549544da99b520ca469f4cdf824a337a87ac04f072e01e2639c04118e543c605d80c1185d044607181108a93010c2a4507b80fa41ea66fc129023a337a655c11f025a32aa5fcc04717f143ae0689058812f025c13150e78b6a3d6a868d0810d5d432e02180310d2a1b2ca1684a2a16704fc8dc4f4d87163d3235ac38b066a1ad2847c39b094535d611b926c9ae335d40f081ef03d635c26bacd7503be361a843c595096e49ca840c1ef2569086614b821891b310a446c4c7980fe01f463c507ba1d6027a83bc631261219c42db8286832306442649076a0e7384c8398c66a0ef18c40c886710af61a1c27f8644a0e70f1c6fc41919e7604f40c8806f0f820b8a838d00325a141a661a83d318c11ce61c58738a0b30e742114ff3885e3fcc9ba4fb98c663ee27b6c4991ed9411e2ce874b268e0f22818c6291dc1409e105851d0b6a1652008c04900210966274825904aa1a22812c1ef0062049c87a501d8b1a16141f8500f81ae40161ce841a9fab04fc2514f718c9e4c32164c28d0c520b223cdd1150bc21e6a7a2c1ab1f4a3dc48364f2b8906398c75f4ab58bb62ad225dc4c309750a8601182a083b3067c0ec4a4987f62922569c63b0c6e18e45694ab9851a2ae2523c405148d3c2e0678078854300841504ebd8f0a13ca749c555168d2ae61458ab89cb718dc7144ad5851618ec97a453995aa14d41ab85389a9b36ec96e8dc2986f18ac72d926696cf06740dd4b17851a2052584d361069a41a2538c5810af6012402783f68aaf155c70a431794e20c5c5354a4787fa291a3cac5e50f2a3902573c2531af1114e2299081162d114e2298aed07fe2b9a582cd0d1a32178468f487b951e294443d8b0495f3326ca158c6495c7160c2bd8f2c914318ec15c4539833a14e2449c893274e228256ac02900560a82565c527071e42d22feca6d05162ada12dc25b1f6216522b3c5670bfa129a55dc629244d2ac6714877a92830a3417547cf89ea1f3c333493780da0b8a3e1c28d0f85249e1a68fd520d90f062df820104e20c4c33f886321a21ebc1e047d1862a18ec1488c3721961f3433341cb8c5e0a3481840938baa084c18c81d7213a1f44924809304d1003600681ca92431674202934a807300e475f4919851a2062078c4bf01e20422489c5af0b9617b2485c0cd22f123e62ce8783078215e2369c1230da50a7e06191b4842f0c0410b861d053e3b6a47ac4c7208d15ae2b7856b2635)) (q (ReplayFast.packedGroup 6 0x1bc0688587002a18c479d90e51f29025e2ee849b04b20f7c8aa80a708de05d422a91c7083202d406883d10582025a00ac0150995025e201809718a236546c785231919100e6358e0d1bfa148c65240979872025c0f68403096a049461d8ccb18da148e1b2807d0e6912d607a86a31ce61a5435d873f015a0d9464a440381ea33346308c97024a22ba160c46f08da161c96886330582191a1efc0a708da12d21a8c55b06a1029e12c816304b205d424e849b08aa029c67185dd1cf245541ef8d0b195e1ee436886bd0a46471c20c80d107a242e463e43df9896030444b8cb71a921ee408e81ed0da2432c5fc838f1a7646ec69b40a78bba126c05383df016a108a1efc25902ea177424d80a722aa0f7a053c259014e05dc20143df893a126c22a889d07bd2c165828c4287bf30fc6288c41023e1774073915d0da21af41398c3b18d6432ca198389186a0f7c630489d893a126c22a889d17ca3434621c5dd238e106406883d118e52f9622a8b05023e177413982711a3e32b48658bc1071231ec1ef8d14960b039c8ae86cd1e7e09c48b5489d8bba471c0688ceb04e22f0463b43df87be2272053ce7908aa2c145f280a7023e039c08786cd1e7e310c8b54be5814e047ca1e80e7021e10145f24ca981ce457241ac84d274e20d2645c07f21b531ce8628c8c8e73030c39c4c718b7e3aa207bc61f01ed2d9e2628b6698cf194c96548958b5e22521e0c59d0781318e2cd934c8ce740743394111823a044262ac1251955313e24c912c986307e40da40fb817e03ea21cc65b08712d9e32d8f9684b3096424d85dd22aa308c618864316ce30948494b67984a313c24e910b1862126c1608c671a8a33546cf8e23017e04940f68d0516ce432c1ef83891c110b06321849d27020b040894c4f8bba22745b34c4384e23662619cfdf1f2930c6618816725cd30c6618816b25cd30c6618815725cd30c60bd91af16cd30be19082151fbd306e31b8ec48b23011c67b45878b0e16441fb4b679942367c5b38c6697cb3cdc452447fa06e46ec23f4aaf8af6160c131489d81a2503a342c3ef1efa19ce2c6858507e50be632e82f88a3730f41108cd8896f030c85044b59c2a3cd46d043e581720314645427b824a146a01dceb51d7200ea13cc57b0b060982116c27b04f201e20d9c313062a2aba07cc1b327f903b688385e681bf16642cf896681ab02f40648c8c814b47fc6ff409b9b720f1c62a40998ce630c204bc38f0712379a046cfd7011a026c0769252811b026c11684d109fe13f427b80971da2196424f808d02a6026400d864301f10266250849f02be3edc06a8f9b04f2452204bc22d09ae026c2688ed10132190c27e8659012e3f7466e4097845a128404d80990c863b4426890510d0a1f0432c8f951fea07d404b40998bb208b427f84f70306026c11684d709a21a2417b8be509ee13f4323863324be026461c91a50c62184427f83e319521964186821b193241cc6198403014a1abc621915f009a097463980df1c9a076c79e433d8282128a11dc0b9017e30d2116c5dd045a39a48e340f981f22ed4a0d422d813608b40468f830cb2057c9f990fb1cd205848de90510d0a08ec25b8f03029a0cf43218fb7049a08f41f2433d9e0612d415f423b9f0608b482886851f6a026c73491bd02be05848f7808d07c619642718da904aa35d4128824d047a40747688cbb24f6421c2ca8643067a32a46df8c71113a031c9bb422d9cd208b48cc822d1cd243ec82886851f06026c32c84e30306132c3188ed1183508b682886850136196417b822d096a12c425b823b0c2218c41868c9920a2026c17b822d096a13742588e691fb608ec318830d0436100c8d88bc1193508ee87d93f30cb23c0c15f422da0a2026c17b8fb5187239a487d86851f060f8c32c84e302c6306c30886310c860c346d48ca9043608b412a823504760944617859524f631c419e8c63113b354444e86950dea36b46828d83189e35aa60dc647183605047f683f104aa33769c7941b01f1317689591c91bc2337257bc2d30d8a509a2b2c6270ac9236e308861d0c363d52339c0c521e1029e6848ceb0bc233f204dc0a7013603f627b8dca814f026c2ee90fb1cd219cc14380a70c6241f2053c65901364fcc73492d50ce643ec2ee82870bb2082c3e09055014e04ec25183810d12094412a91c71f6a439c07e84a509ba236a483d00d0c8d236e2ee8c5d236234fc68c8cfd1afe385c64d911b023e039ca1480850dae052a07ec5dd0996236c4838d6b1bf2384c71185271d25029e0be81790996029c11e84af01f919ce04d8e7123de131c27186310ce641f487d85dd1cd2471ca0d92d50cb23cec0a08fed15ee430c0bc900d81de44a2738ce690bba471c04d8e7109ba46c46e14fb5873e3ce61ae84a30c663ce2738c5dd1cd2471c6d4c4cb04b10afe15f86469b2f01844304bb581aa2182201cc5118d61784632409b8cb2026c2018bb50136196409d81751b2e100c26b84d102123ed482886851da21f04126830d1fea08eca0a85948807026c0ba8d97027622e49f990fb1cd239c483b816702e23a5c76885d911b61a2412a84a509ba30bc8d8840291b717749888255185e319c83988db1941365e04d813b04b20e84a174d4f8442486a5dad00d015d100e186821b1a3233f463280e721ad02be31890928137) (ReplayFast.packedGroup 6 0x27347d089e7082626ea1f5c0f9061203e41db83eb140a41d43e68e311e124f0c500886913290fae0a680f907d60eda279c62720ea1f4c4e0875f08960d0c1a68fbf14110fae1f584f31f42183c81490490c6e2712307ca1d0e662722279c4e713b63884814863b2122263a1f5c42907a20d0439a84e7133e424471043b793da0c243b0421586863efa07cc14d0936183c07c821513c616bc24084f30cde273210ac9e313c2269c2b989ea81f3183c0a6849b090203e42d78f81076e0fac10a866f16b90fae2148f81135a282c18986371fb219bc4e943b7829a183c07c83b707d616bc33789d0876f183c24d814d01f210a43188481061609ec1db8313126625d44ad8b1713850ede4d18ffd135d03e61db89fd0ca2127424d848101f20d0450743b78c320edc50289d1135641d47d083130f9a1f6c50043b78b8e28141db89aa8c3310a430c85732092268a30cc9b512662722307c9ed029a126c3b085af0c1e18643378b608c331204185827b13963ff450c460f8b5e3e043078b1b170618645ce460f8902183a3b0ca07144a41244e545678cce159c33247358c76437234ecb430d0b297454e8037171519e6328863720023c22279c5af1f020c2c342827b0cf20c4c43386991c7e13cc53a8a3b0d3a2cca33cc9b10cf22ba2174c313162d0856318830b04f60ba41898215152a2dfc58b8a54842b171c2148f851fb21df43bd86010c6e08549358a5e85d32c2c5378aed05d218bc79147338b86306a1f5c5af1f02126c24083eb0d0b0c2c13d868506263bac3f286991c7e13cc53b8a3d0d3a2cf2342c9b115d619e69778f088ce70c2c13d887a8cdf17342f74619875a1954318830b1546298c13d8b4d051a08045cc85ab25123faa307c5af1f020c2c13d860f0cde18649678e61148a1a745a9466f8caa2e3452e8b43171617149da4619950214dc554460f96262bcc29b8b208ae74f6418988c127be1f7c253869710d5104e75b8f0881f310a407c862720ea1f4c3e6875f1c62112c1a18fbf05d20c4c76a84131f422e4a209cb29069a2d8a174d2db15d903e65a58b19125e2d942e68fa1173614642e1863705d22e5c2d680f90be2104c03c42e9885218ac1a685a3186e1bb422582e90cf21d821dbc62720ea0c4c1db43eb87d644dc2e4934087d73e1490793df0c6e26c207cc0f906190d0676587330cc9067e8158784829b001c240814d061215cc201414f8c524062057c9b30626271c4c2896b015e27620a6c00709020fac32b86310c1e10cc2638e4b251619c480184190b024b442dd8523097e11ac0a6814f068200b47ef819f064209e2307c007144627a42dcca03085226cc49989c68b0f216450d43eb87d615ce00a846f93d22834233ca21138e27643139018880728844f48a2320ea1f347778a03205241bc31d8143213a26721f9c3150ae50fae4f483b39442280c51189b3141a0c4c1d943b79e363a6a1d9c6610fbe23021bac291051a29a21b8caeb146a2c3401b8a6c857f41244dc8de513850a867e2907484f715fc31985ad012a45ec44042698b42259a127c9c707f6276210aca79168a2cec5a3828d0a2e396a0ecc5ab075210a465c40af8b8e16ac100910f219e3c643008fc2812f01942358522802b0054725409590aa18cc7df901f2071001e04b8007283211bc6108c1906861474308849b015e19cc5f78b2a800f025c00386570c62126c184846f117602bc04a85db231e0764232846b07e2164c1db83b3019e3cb413481f3186507662ed849b015e0fbc34291d907e6013c233837506e208542c98861185e0a6403781d904d102be02491dc812b025c003849b0c6222ec32b80af08de1154127846508da3a1c04a907120e64504201424f8bba025c003830b093618c412788bb0cae02bc2378fd7115e05ec263827a849f03646cb9392819f18c432b8f3b03f60afa04ac3090cae19bc26384e70bb21f04344913b049a0a841de4007812a161c04b800707d60f9c12780cf02c616e46128c988b73177492281fb1102191c30785b911cd033e04b8007112e02548d9858707d60f9c0678253049e01242368735060a326430c8c13059e307239ac09709361cd44304007812a161c26c846b08da025c09f846f08aa0f4400348af82c638822c3c5870129225e04b813f012a0f442378455112e11b423584d904aa001e9019163099632847098d051a8a37e470480bd071622fc00386d122b9225e2378095012e176c12a9151115d1cfe116830c812b1cfc2378433094a025c09f8455236234fc44b846d19fa047c5828bd9019e3f7404a84be97b333f464d93491a32057c0ad8402960b058c0bb8d191916319244bd1b11c291cfe04b826b090222bc23584e725a6225c39f48af8996388239fd1b10e7d04fe09f8f1e913b35b44fe48978b7a17044eb473f86f627ac1bd89db140a44dc507427b89ce351c70a8ca318d209ec66b47358c2a509235fc6152841161e00a8e208a4710cc260446f8bba025c1d090fc849b093412b859486f7166c8e0880484b316fc2de8a1e812f096404b941b074217748aa816f06f6058c22a8bdf177a2fac5828bd886f7025ca0d85dd074216142c6846d06f61afa201cccf15f2394c67e43df866a0e0c1b442c18d6e50aa04bc25902de025a053c7b9117e1b4204bc2590bba029c234846d08de025c73c91c70832))) (q (q (ReplayFast.packedGroup 6 0x189c3128629151509a62d482688c3316fc31c8ec48c1f18e49f286808b7327041e089648b1b145c32a828d24ca3902279cce11a72116c6a044b5851a4b82246c655123111be2028f2a88cb26a44fb89bd07822582201c9a7135e0d344d143eb862626ca0d8c1b110a90ede2d487208767184c32242a183d22b2a13fc1ed1dfd09ee32d8edc849b139471040d781ae204a0a7c8c3192503e60689216815f382c712853f1b09025e1c4838f1bc5014e2e683f6802b126c00a861b00a6025c9f680af19ca136426380f8815f005404b851d0902203c41188171ffa20ba04bc0150c22126c04b87332845025e00a861b00a645bc28e86170c2206ec60c800717ee30b42938a1480a7025c00a8c190a3a014c482892b069a235a029c0151846014c00a85850b1a186c30e86170afa184424e849b02ea058c0bb84cb0a4611b40a78f54812f014c24d80150b0a163430d858f0c3a185c28e857d0a3e184424e809705ee148c5f4846d09b203e40ba816302ee02bc181830f029e3d5441788372162211a057c0f902ee058c0ba8be90b0a186c30e86170afa184424080af029f47e423285f081f33c0c02e841b0b7502be7aa8619102d025e00a84cb1845025678493c11361014e0038a0d000e120412680151846014c00a8007080618740b1909a80a7005402980070902163429184d908dd014e00389e901f20eca00ac27b002a3f440574015829e0c1402989e300a609ec05782f7029e126c04b865b012a0edc00a8a0f05423ab413f43b7876e2dc213fc46b1e120194505401584f602bc00a827e876f2e7c5318aa3169a00dc5cc409590aa07dc04a42f789b63bf213dc27b0612014c4f1805313fa120402980af085213cc0298a0e85eb18ec18a828b19790b360d590c685974eec330856f0fbe1a0a13dc053012e02bc0a786311056126c399414f87d602ba067c049009e0fba057c60f00a7014c18480ae80a702bc0678305093609ec24080af019e014c00a82cb09b6053c2358065060a0edc33790750f9a38c4784898312d2284c4eb8b0913890b2e067827f8936148c2c0858927a5014e0578ed1015e197413f82971106014c1658e2080a702bc067848d1106126c182827b25a2316c04b8f4b07a209fc14b813f0cba115417b8e2108da11ac9ff82cd1a0a382468d8d451bf23544129811f01ce0e0c19a805309690bce4ff897d006e258a165c46d27fe0b2a13fc097015e04fc067849d1fea123413f846b110616e432e82f305ee0bd43df93f1228a480a13fc0cf04fe025a2dccd451b5a0c946ed448d891a0a062738e2084ff127424d827f050246847f68e8b1f29123644180ae88cf38248828d8288cb09fc78540cf815e0c240678007090209360a7801508cd033e0578007019e464424689e8819f02bc0038402815f025c05780cf08ca19642e585af25c6463c7b2849d093609fc140824d00f2467c00f83bc88cb0fac067c0af0b72025c2ec8fd70d12119406745b9815e025c24e849b0b72339439f45b9815e001c07c89e8815f16e418580af0b72202c2638673015e16e424d86310b5e1fb413d87350ec20c4c4f088c112f24f944af47618e6a0c4c3b089ff12c62c5c4be476186262334460895b27ca25d239ac9b10b8618dc4d389a31d8a26aa339c0af0b72126c3398097015e16e439a85af04d6127424d827f050201e443b820100f221dc00e801f0c62228c29a88f31e8a250a39ac6310936201c399c28110c116e605783eb9e66025a142c27f050201e2141c283050a01e2057c00713d20fac31880070b72288c26388f51c9602ba2dcc0070b72288a1f5c007012e127424d883f0e7d025e04b865907d61ccc39a85cb1eca3bf48d492e3231e0bcc7438631141e27f415f89e28e670fac04b87350b964b8c39989e313fa172c8d48a0922422702399c0970e661cd61f5860f800e28321f5c3eb1da2025a246ca21140627647c28e9d20e90fae04b865907d618c4246860f0b963d9477e830f1d0e0a244d391a90c6227941858979102a257a307c48d000e27a2246c09707d6479c04b83eb091a025c1f5918f000e26cc50185d90d120c3c4ec8f8506161e044c2896b1e32443a1f5c097000e120439a83eb13d2172c30785f307f227ac4f0934f13751cd604b84db0a46162497143eb812e0fac399c5cb0bde183e2d8830c87d7025c00380f99f56288483a87cd1dde26cc07c899d029b1a3426f89d91f0a280a07cd0750f9a1f4c50182911dde189c2148f8520be276478b8a1a812f053407c8fd1012e03e424089e3029f00544f589cd12f2053c4dd409781f205347e8809685433b4c8518305147d025e15080f9012e0fac50790750f9a38c4307831525e6265a307c0f9002a3bac4e943eb812e053415089ad141e270418986270fa2169c76c89971ec6282a150ca11012f03e400a83eb029a120430c866f0c4e41d43e68e3105423c241fc860f0e66025c4eb4733a7863c2480c89c510d22632337c9c913b638fc3c487850e9638c49b08f09142e484c50e46198c32189c83a87cd1c6239949e089a52032268a30cc9b51392276c1898e3f1c9e3baa1dbca2520ea1f543a5830512de272c00a85a9076e2772307c5810b1217c21f5c14d01f2289483a87d50e96272c2d383b7002a27721dbd1f326c20d0c7df8a1881f3053407c83b707d60c244f089eb0682) (ReplayFast.packedGroup 6 0x13142648fa3059a2a3c2fb8ac509d6294418782ca958b134c56d45f78c4e10a48ac8ac516ae2d4c522863f0bee2a02547d049059b06cc27c85cf120a228c2628ae909d629441878aff0f160b32528d0650c2a3d723c5c5a71d9a3adc3c58ac6859b169c5688b7314a2189433187d30e260b345474ae9836613e42e7890509a62bb41878ae915ff147c59c4ae98c3a2ba2576d0650c2a191230eceb70c392ba65b68b7295b72b4c8144ac98c762b6a55bcee7156d27be56787d115fd222e31985b51ca9220e3138c26886f2afc3e88ae8836713142648883140a06cc3e08883036613144f08627132a10dc4f784271cda3b444d548838366220c3e084c914421324564843713f227247b589db1f0a1df43a98b9d11152b2626489ea910706cc91f888313d2271c3138fcd13ed220e3e084370b363dac44190491ada26e2441cf6b139a277c4419374886f13548c790350a264d441bcc43707320de4787833e8367132426281b3140a06cc2628a03159206cc26285bf0b362bb45e489ab06261f4476c899521de28025e4c5f90c4e1d3c57f4aed8b7e13144f089bf1da61f347188ee521222652564c1b3098a281a221cf17133506ce2648aed179206cc4e484ed13d610a451089b50b7e16741e08443136a0c4c4c3862f051a183431b90ef1439110e4da831306422b244cf8d331bae30443f187df0c760a44096874b0ef2491c933844322c242625decbd91d0506ce5ea81b31376189c9d889c7134626f42cd940706263b644dc8eed138906ce4e389bb03662ef25e9cbd313952bb68488aec97b31dfc3f293ae95db2f242648aed139226ec4e3898d062a2ef25ebc62912f12f568248bd495db2f242648bd71d061dfc3f28aed09922f248248bd793d62f562c289e897a741244f64bc9939627b4264904914492ef6313914313192ebe18981ca8afb06ac2be4bad8c5e0c5414584290ad63fa25cfc7c112ad2e761af836320422872594c21316512e6e4759332841f03447ed405580aa083a1ecc05507b10bee02a82fa84670154119478980aa1e225ccc0551961035e02a80d684f7015413d42f980aa0be25cbc055234d2e5602a8c98920f0154483423180aa08c212dc05504b52e4e02a909288e70154239408f80aa023a5b8c05521c92d9602a8fde96c70154945411380aa044a5afc0551de52d7602a92e4969b01548604b4b80aa48925a3c05523150f6e02a83da965701548e94b2980aa4512005c055001503be02a80ee88e30154238459580aa1652310c0550c412c6e2d485a714892c262e193a2960b263c145897695db28842df8ac99dca267a2c5cead275d160e2c1858b0bd929863e68e311cca025210bc5b1041a085a493ca0101262652430c7c11591204e2df93bf1009185e18989aa8c2343bc4d845d59dce263a290c38b0a41163e43083ee8b1b18b42c64339813a204a16ec12105b90246048833883a717540e945859d6e4e643d445398c2a14e2245c385091515b60188f4c854300cc15042178cba085a2b5c56d0ad515261c3854885bb078416e457d8c56249a290c3c7018646dc7a0840e8a3f2ccc8588b348a3b03741d08f2880ab302c611816f1816308c0ba8054802b126400a40558c22015432341a7869a285202ac1631f5e015428183a1002a0cf202acfaf228e147c2908aed002a4e6c5eb817700aa185c5f68c19006a2fac6108bd517be2ef40928f4c80ab2f5c2c2857d0bda306401a83430b1e147402a824728362ebc0d38bf7185a061c15041a78b1e15f41238c1906862fd428e8a6116922e545d68bdb069a149c0d38c4717a52bb67d784f71851046623a811880ab01545f380c917c5236e030805f05c5185e30b804d04a62fc446d4a8b8bb642923abc3d30ead093e1278a8a8be70f8420c43d98b9a16541ec85f2841f008c00c8021041e3b6a565c39922a52ac6959867095473abc7f081b500560d5a545d1b11419001e003808c94c7078c5fc4353888a0d4a52fc4110a15205601886a285f7197417d424398aa2052119c2330486165223cc61308f129566688bc91c31205666f88150246329a24eca55093a383c1c78de894ab0e441c583931be512761c683951bd9126e24e849b00f124de7e3888a80df01bc49b4a47967e0fec5af4a3f8356169411449439e12286a183c63d060d24ae8158ebc912b172444a491995623e120ccc77f03311d5e1c28756920b16b42f640538092013c0294833828620ca01ec64100791eae261880a8cf3146433c454d8a2e1eaa1b6c5d306da152a0e9c1d30a99042e1bf810b2119239e31b874e86f709c41bd48d786863d6a231d0ff0c99042e0858462805b0eec1dc8bb10059151e1b18546917718a47b844b58c5e12d2457c64105221ef2451c5cf112f09f492148838efe1f5c4024881989a0f1c6a9486b8b0216242f6409b81363702434c6130c8d21869f89342902b315466f8cb2902708ec05b8c828fdb201483a89e88fb727a44af89e712f2493c4f247bf92b20c444ab424fa23e093a2abc5571a8d1e267d885eb23151e168e1802523a112466ba8237004612422fed3e71b110dd61ba85fc8ec328fc5238a608e7f168496c473586ba0d6c03b91828e670e541c48e028e43386c682845b1c111a2607391888373439c0dc46738f064a3a337c5db204d198604180810af1187656986808c37)) (q (ReplayFast.packedGroup 6 0xac767836a8633036424c8f5d0c2650ec326940d03f629d409a8879058a3d247c6831894eb41e406c8a73281a1c1c1b5c9c9067f26fc15f89ba8633145404a89c881b312647ae861328761934a06833f01b204f40fd86231e9201e443593d106d629d217ec21306320c0c0ab82fc94eb27244dd89bf0cca1f347778f8513710cfe24c864d027a17d420a8411082e140473f878b1f1a0cfa1b5c4d306d64f1a19fcf47067d29ce2088f6c94c309447db4a478b4e186c3314a3b902e35b4411464b802a192a513ce7503363a624f7cc89056631da495cb9924d923a624c808c917f00ac287489f9f322e5a43ec0ef22511e662d48fe7244608923c5c04b1f3d18263e9875f0faa1d2c3ad84290b4e189c1a6906d1d4635848fa9099089607a41c9860887ef169c313828d1c521e621f6c34323760f241d283f721d60fb23b5c9e30ed626b43c5830b12fe259443e889b861e414243ec201138218c44a08b170e5228243bf90031d06131c4fe478b938218c48f78e6f098e282445e89fc8ed718c418493031cde27f44e088bd141103ee1e080fa8ec70a2c48c472b8c66408423586448d3b3e1474f871e8c1b3e146b687810ad23c6478844a98b3a4a02125c27112b5079e0f383090496270430681e7260626f4276863909521e2c75a87e10ece16fc2ee867b200e0e944dd8e671e560d7c1fc8ab5049d18360f39303137d12a60f383090f1626f403482e511d238ac59f876d169218e434087e50d321f7c3bc87e10ece10bc254938b094e2cdc1d8848320863b8c73384f10312039c1c2814908161d0c36d41e793461e2c4de86390c1a1a7453f8eb50fc61f7c3c187790c621cac7f181e68e5718344de878b0d3a29fc31886391d6a1f9c34d87df1c8a1de43f187830e0a21f407d81e7944e23d453a8a77241e1e8c5e18a7281f716fc2cf820110c609c43d68c9f0656179c19781e7072604ac07d469d8c1a1e2c4de86391016225403484c9098e29f41858a7514f229dc2e18ed5144e219c99187df04021d8c3b58e450d3a17fc175460d8f1626f431881cb0c720a3444d860d085e2cc426388f5101628ec3958b37245a2cca44dc1cb0c6218b4599872b061623d40348b31166e3b2c2df8b251786401a395ca3b10b24f8c3958b34912f050c46c478b862a0c4c4d192d713191db6184824a8ed33efc47291571f4d1afe214892a8d3b10bc77184832546113a30ec313168517de523840507fe2c9a2c6c31512ad148652c808d14b910de05e83d3117d0dc68d18178845b0dc484884ed086e06cc27b85030932127c250837118560abc1168d471c2a190c0638b971a0e1dbc68e81631b9908b66e6865f061a08b46d74371898a10dc0d9849906e20234240864f0b1a148450389cb13f627b49e58ed30852189c50c87d30e262624169828b214e0aa492b8a1e8a43220c290458d934216fc2c6861c86e310dc0d984c5093213dc240899d0bee3dac81a83708bef27a450185f714451a163b483068c3b2afc5678bb915990dc65bd8a0313ee27641b88a1a8bef4ec44fb458d932a4ec44c94521937616144f0451f80fa148221bc0951ec610da179c50305e510de21b802a812b025421bc4a1093e140c14285f486eb40dc472437186c63fca04ac02b0f8200ac04a851305e7105c20a8f470c9902567d3809513da4244166c61b14c2199204acfa70c3613e41669091114609a433190490f9a38c4732809513950b367d3861b09f213141228297059a16c41828ff71c5a057439a92e8848b228c54783710cc61f347188e6527821a72015c2450366005c77e84f91f964d1426284c913d6281476888a3133e10a44e489f9130e25b4320802a859b0bcc4df42458366005c9a284c51ed63bf47e584f90c3609144dd89e10c363f344ef4245857e172c1228ac114d22b6401b8897145909167b28ed1061e0dd44518371255a19a452940178992005c5128017099227ac00b84c9133e132400b81b3048a0b2e18a85dd05963d9c4e4863b1fd22eb42b8889f11363a9455342cb862a10a431d8fd9165a2eb45434245802e13142648a048057285c4da834d0b19005e0d9857f098a091400b83210056096e12488a280572a3c50389ef0c4e2b14835863b1329005e12281b30afe005c2898411082a0c84124802b057e2acc1908ddc84932d2c7d88f2480573efc42a83570c9a00ac61840178366091426484ed09f2228c5e980170c4e4124124401797a60c8455984370b9e2414451825b0c8a01940e986230d7e19348dd8db110f212746768fcd0eda005a12dc9e721622792124c98d12b638cc4d142458366131416585130822105c20a825b0b9e0b342d88305049209f412290d517350b3616692dd0d0a074c3268e851bf6278212dc1b30596144c20a8417082213142648fa3059a4b7412d864503a61854311864d20ca3a14429830f08f237ec4f6878b1c762cba12dc2cd0b9e15fc19f8aed061e147c2d8830504fa096c5cd922e8a3f17dc569851f08523f649d889ce8a3f187428f45f78bee27b219fc33f22960de22fbd0490bed0b362d68fbf24b22d7a165c1b3098a13e416585cf114624141668685951e1a144f0862714a22b1618a89948d0b2d0c3428b6e951f16a42d38a3c94a341ac76c8ac8859713e40d982cb059b19147c686150bea094483242cb836613e42e789051146) (ReplayFast.packedGroup 6 0xb3404d8143048a366c1d0839b1b32368c6ca8d29204a1aba089c1370c86227c089846916e10b36251801502f10b2e1228d9b073e00240568f3884bb2bdc35740ad848a366c00a8d88813709146cd8009180a026a001c2451b36002460280030137031c05f80b91b32314464683a10135000e6cf833f0006368204dc09b22a9000e66080e523361b0435b86cb0daa367c363803106d636641b780ad000601fc0428c51191a0b340bb8c4704ba17f2056c0d9001205240a584a5015a323427183e91b2a2fec1bc831919d622b480d82ca86f30c446c5825d84ba368a1b7c2451b36115423690df19d502b61228d9b0012475c0568d9507a247ea1b5c2451b3600241d091f928663232122cd89048a0d460bb8d9e848b314405f881f1a1a01fc6d080091b3e05d466080e506a213bc6cc836b23361b0436486b70d961b543ba814b094a091422a84e307a20f8485c8c8c848b368406c8493021e0914675436b89024dfc7d392dc86a33304072807f017e120406c8c0317fe3a348a6818b0d5a45841a88447087e1b7c37185ab1b2a1b543b883870292052c24a8201051a0ea422c856b0dd50d4666080e5017e3a348dd937e8633047c85d42f3825a4cea004cd9f00120a7618c8d2e81ab07bc5fc400989da036406a8d0d02c2314417980d51a1a0614262800919d64e4414e90911e010a760258137212200aa06ac0d909da03548b0829c81ab0354660833f82ea362206ac21b067e036426484ed01a90cfe05f80b918a2430c64640d581aa0a7662881771b1103560c586df0daa039407f821b0286061404e807f02f20524172830c8013367c0048d9909f23682004c0091b3e05cc6288009067e34bc063811f09da062c36f86e10d963cfc06a91b71b1e46ec6ca8da11b3e057427b8d0d0d12366a06acd9f00fe05746864009867e34bc0638d9f023e13b46018bff1982038c06a8c5103163a3436f86e10dca1adc3658f3f0d861bf43a1915d17fa041421382af0c820a2c9c2862f0dd21ec43ae942b191a0124015848108960e2c1e39139236e305414e840f0012167c1a8929c81ab367c06a8d9b09ee368206ac33f1a5e0fe46cf84ed0902144c06a81611a1903562408cc101c6031c90e86df1e863a3435b845508b64dfc06a8d94867f367c18cc16f1b1103568bb8f2f191a03548ed42fd87ba3cba179c8ab191909760f1825d1ae50b361c883850716366c6ca8d8f07d211ac79742cb84ba35c2122c38d070e363c6ca8337216d0366095811f024a361c6758cc101d644a204dcfb11696430a02ac5b100a90256187889680af16b442a8fbf0c6615fc7d38fa9238a1da47bc801f1e7a42fc80f40418082015c82480951ed60cfa04acefd0b963e9c27e890480af272c82480418c4e005c0208f65061e015c04a8a91160e0a34334923d14a5025604a8a6d087a1f045344095861e1f044d5843d11523f2c04a8a47158102563e68e65221e48f45164057863a3d92020c6270c9e005c2bf8b7926ae2d0c54e85a70cc61f543e9875b0ebe01045898057171a49f4144876917160d345f9906c80af189c5a185a70cc61f4c3af8929153a193c2e480651f1a3ee45e78e9117160d3401b803d208a114452e8adf090203fc2d88305052e38b46614041851a10f49628adf1ec62e3200bc4ed08aa12649a28707281a3d7432686130c2a188ca1d80d9002e010402b82cb0bea21ac3da836f27a20f2c5128a4713da281c50c884d0c11015e9a284cd0a0217d402b8a25012a27b202bc13d05fa3fd2020c4991eba184ca1d80170c9a04f430a87070082015c28085f50f6a3fd41b782fd05990256824824480af12647ae80170c9a04f406c870708aa1774276847910be0b2c74b85f50a1612747fa82af058a05b40b788a3037a026c6dd809505e607a42b0879f0eb21bd43b98d171aee32fc222805685e722046aa4095813636d42938880808312647ae86130e0e503432680d9002e50ec020847706be217c311845509da025416585f510d612743da836f27a20dac4f542cb8932193400b813d1eba184ca1d84150822105c7a38e7f1f1a0de204ac707281a285a020c4ed099a140450b8a050c2650ec2fa87b506de0e04311845513d60d341b580470631005e24c864d1eba184ca1d93450596145400b82e10bea0bcc116940d012a133453980d90c461c1c4f58041050a127422a84ed06de0e8c1af8a1706d70d345028e8306321df402293db12950106311845509da0d0c1ae835b072e0e04012802908f63c146008041140a0c661d484291d063c8c3be877b0e961d7c2288129092a1dcc50b85a3121e4e741e483cf018621ba165c2f3012a133453980d909323d74309943b0c9a188c3838415082e4b7427c8f470596169c18c90491d9a3adc9e18ac68633169c7a38ac513c24bdc52881d31d090b2e17984cd281a281424c864d1eba184ca1d8415082e3d1c1798095281a267c16589ea85e712647ae86132876143c28982f3117d025624c8f5d0c2650eca069345012a0c6420b8515045a289204ac4991eba184ca1d940d268a10541b78515012a289218cc4cd14e6036424c8f5d0c2650ec326940d0e0e4d147a3802b0a2a0fe418c8b9116ee2e9c34e8b68863327b48248b6117161c7c3a587d5148d036624c8f5d0c2650ec326940d0e0e03645398319266217d420a84171e8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4c6bf4379803a007c7378635061614d212bc3d30a7e35fa057c04f009a0124032825707de4fe405788fc84af095c183c049009e163a12bc67b06f2095c18380690c62202c26384e107170054322425786f2434c47f801706f2013c03290d316fa23b4187857f003e018c2fa838b10d6131412b835720e50e2e2e389251fd224321bcc67b06f2005c2758017009e0194187838b0fbe1a5c00f8063098a0d5c7df8f8f1c12245447d893484af017400c80a904ae2e621bcc67b06f2139a1c5cf091dd623f21bcc30f009e019402f805d003e0124030806306ae3efc1bc85bb095e4d0c27489490902212c40b8627101e3b8480c88fc86f324c449689e30e7e189c76c436f899616ea1b5cbb1268508d600c801f176608d21b4c7af251d0c1e4868953009e01944a6892f060e245c0278065129a3c243f1874b0b8618dc00f806311da0d5c7628fbf124a24fc26c936111fd0c1e78487e10ece170c027804909060c1c47f9343074a0ed4803892486a319fc3d78fe2867f017c02e806100c6212a161c4e70aa61392005c2c300163fe219cc5a726a619aa18cc5c1267d0be6219865b11c90b861888f6085bb18bc96142cd89a24d7c25e42cb8b820e9c1fe83d6854b169c2e38fcf0faa1d2c3a9829d9cbe2f047ce425d84821912122c7270fc642f211dc77d0fc620ec253423983661432006c3890a7e00341b44235a8762d9210bc3111365076641386708387391c07d41b980d216bc7d385331e76005417084a282e305c44d681b903862834034880b112a0c2c2638a0b12fe25944f1876b138227f4146862f0402076450841c38372070c3b58a108387070c0dc863102e226b441483130b7e3acc3f187df0fce1c143c18e450d3603ec4b288f513c627f421484b512fd03ee2df831301f63b0a0e1c217142206e431b8a0b112a28340b889ad0b7206e410b8a110c6e282c44a8a0d038618c447a89e313fa2ef44e042178ed606e20e1c17111364baa0dcca0f13c6189c0b889ad12fe0a3410b81b912ca08042d492af132e0c7c11a8f65141a3f9c89787d30f324b140d58a0b10b228220dcc21b042e05c44d6897f051a283c4f186270372265c18882d325be1c643988e5d0656031411c8a0b0a3218fc7b782bb0386047c0c586e50e1a09dc2cd90171176109c7a1423982e226b4507897f13c60a3410b81b9132e0b4c188862725be1cc41958e5d047248f45064239818a25fc4cb82d302e226b41468a0f13c6189c41488250b364eac13987d50fa61d6c38990c70556068c0819255239228241a585590a5106e618f8f65141a166c9d587d3046a4b140dc42358d1a27c48f693071139085e0b889ad12fe0a3450789e30c4e28449759227242a265c31b81b9a1de282a0b8ced113c6284410b8a0d0372270411a81710efe1f9477392d7132d08d64158a11042e28340dc8e2b13fa278c1848631138218644f884290b7e3dec4bf82970c5e2b544cb421793c601ac50782350c4e08e44e08ed30f9a38c43e987131fde284441589971dca08ec2e3821713a508e632f823502a227f40a18069141e278c9d489c0846b283c4f18627060a259411c8a110372283485187d30f9a1c4c7778235047725944bf824510aa28240d5823a848b25fc0d1823ba18e42744cb4239860a25944bf8a0f13c6189c32790a30fa61c4c11c899705160b4c8638da70346282492a863310aa282c50685190c7e429c9628ee91c5210944f8830f13fa0be48994239941e0c144b289e321461f34777909d046b050c0a8906f13f906e633d81b9132e16fc507859b13c6189c04988c9206506e65088a0f1106278a0b8c14302a2499c4fe4121837230c2089c0f3209904461cd84f721d9023e0478c9302de3282047cc9317a2320c0478111264a31b2047c0610476031488d80030472023a088c04b18ee038c018811f02220abc08681130da1044608888db191d044e0258c77023a013c64b804d1912298c6524111809a012c63b89ef04ba0444089824518d9044e0b88c35005e013c64b82350672044c1c48ca482270974026804b191231dc090811301ce31ec0ad8c92846b05a4650417182e2324a088c01d00c20a7464281b5022208fc649411180c2007414e8c85036a0974026804b13de32240f08c770242013c64b8c35005e4c9463681110da2324c11a800301822fe4652429d854a31b464981751941097612e804b18ee013c64b8ca308b6327422a82d100be0074030806309464c9427f8c6d19060a948a78c8512a2324a12ec25d1936013c64b804b009a31dc651845b193a32240f0812105ba1c743f58bfb190613fc49d425d809e325c0258c7708b63274031805f08aa50bc6514245a1560442089c1e10566248a06cc335006a011c0f4805b0e5a4a1420282a0815b01147f8409b9d2e05e2001cd9f00060a72004c0d325a9000e6c48003103e3432001cd8906a2000c19f8d9e80070b2c628807f028609146cd80d9198203940898ceb000600241c083a1073636646ca8d2923aa1abc35586cf0d6e1b54086919702920de46464009848a366c00480ad0679000e6c38cc118a2036404d802f022633ac00182cb1b1e09748da8349059a1aec0a18d291b320dac6d042cd8086039436286cf0d46509c16a810c84bb1abc12e86cf0631044e66082cb028609146cd81850012301409b81131b0e) (ReplayFast.packedGroup 6 0x17400f804f0ff618a44018315228620fc03288372062203a02ec05d00664274403405d803a013400f87fb0c520a3441b8637265d013602e804f009a018c2a780650ba6108202dc05d00c6016a019c033010e208c00e8033015213f427c8143003e017c02e806100c6452432e803f1036134c40893dd0efe02bc841876d108d02be027804b08f60c3c18a8235100502a60198143003e19ec026808710460b0c41b8f090fbe1de425583a9101d021e0a1801f0962054440383130e46211c0438f190fce4ebc49c4087a13e1fea019c01f0cf60174026804900c200cc187831506260c1c401880704be49a41434033803e19ec027804d010e208c0a880331bb20c841bf88371b02381429f8e1e8067007402e8063098a12cc019841a810f050c00f808702e2236440b4087809e012c04392051035021e00f801d0c7210bc3d98fd90b7e2044208883e80a74c4c3d8401f80a60cfc00e801f00ba018c7b5841c803f4e94043801d0822196400d8019003e0ef40a98b29009a012418e825e810f3b4404340a5898a0b32043c01d0822021c32c8019274a3bf428084f9014a05fc91e91fc814b006400f83bd16960c32043d0d30992419c00e805d00c2018c143841d009e013402484d70149016e538841c80a7007402e8063067e106c029804f0092463c67d84cb27e64252029c5d1009e01342338836807f013c025872080670174031805308450076019833f00b6007472c8846803b007401f80330cbe0dba00ec80f007e007441f804f0092016c043884f0b3a16fc027804d11ee10146bf8e01015209ac2f387af1c623b9c453837f1e1223f2054c5bf009a012473d825f11fa0c3c76a853f2205021e02d821b003a20fc2ce8049011e0fbc1d383fd183e021c0548ef4810f16fc32887b10f5e1e9c7188087032e3b9c9d78f09039e0c4c37b8208815300740278049107e0ff41f7830b00b6086c2ce803f011e0134135827504be0c3c49d93af20161f8c5e0811f0f0602bc6e19281047e07246b1405b803a20fc024808f00ba013c026801900c20a1c054800304e22a2c42e8bc1015d00fe019833f101e007401980cf107e065402d803f061e16149d787df0d2e3b4c4814195803a00cc41f80cf032a4cb44084195898a06544798911209224a20cac4c5036a43dc0ca41b5898a18dc41185852052232a0cac8e30b0a247a067c83f032a033c26484c512a623b44868925036e09ac0da41b7809e01340248e7b15162534a0288fe819f065441f8049011e013c02680cf20ce23b42ce81b504d639ec545825f129a23fc1878ed507fa1f8c700878304ae4a020dac5bf009e06d447f8ef50f5e38c47728f0911660dfc4a641b580b600fc492830f177a24320cac83f00ba006400f806100c60a1c054800304e2092c43884c920060d6483940cf819e419c4a940cf80ba0184143887704e2000a057c04f009241a4632405b899e033a01fc04f00922ec49014033803a00fc019883f1fae02bc49d805a815f137c408405b811a05c42e8804f009a01242ab8811106e206c2eb84dd07e216f441183a5101e1e8c545877d04d619ca01fc01d0066016c41f8049009e4fe449d900b06160fbc2e8803f003600640b883ff1c021fa441b880706c60d8440d8ce51ad21f044118d191006051c0a281c5195100ce0198811107e02bc40d804f009202340ca8191108e4fe42cd84d1147506562e8883706c6144c268882326ea24dc40740af809e012c26a920480b70c745d88ae316b900ce26b80ce803b02bc0db801d1eca013c024836b12022ec45718b5f062622da00ec0af1eca06dc057804f009200741b58900803b02bc6ea804f1ba60e14024808f017a01346bd804b19e606540db85dd007e0074030803321c24c946638031023a016c20587570eaa077c0ee8f3f0006356c8f081b5046e316202dc04f1ba60e14024808f017a377402d86bb217234449cb8ddb0962247c818888680b7012c679811d006201346bd80ad1bbd00ce00f80631e2a356c01983591ba100ce0268d7b03ba00cc0278dd30092023c0258cf3007e0cd402d9325198d016e1c280bd023a395c02d87570c4e1d147708366832b06dc05785dd00be013c026803f0036007c024804b00c6023c1e985af1eca0de40848f1506b232ec2078cf31baa35ec6e98cc71ab6374405e838501c604740ca81dd066a1a9402d869f0eae1a443a283bf069a0f1404383671c722512207c3d31eca16bc027804917622d7c9a188b7062624021e9c049009e0dac47f430b8092023c027804b061506de05781b686174e3467c41b78092023c02781b71eca0c1e02f805d00c2018c4258bb115c62d7c1898806836f37541e98dd2815f02bc183840f061606dc48988fe836f228c0578307081e0c2c2e58905061e06dc47688df10b601ac318887f162e22d20dbc05f00ba018c0308c7f003e0d6400e81b707de02bc183840f061617442ee804f003641cc21f8e011ac637bc2238c1f127e24d4263854112120424447891d199e0a8c48c4447869a205a21fc049011e013c1e983fb20d2147c6f3430b809e254c48085af06f22444032806900d6434c4a2894f11e60c2c46389310b46171443b865504020fec2a6440f815e017c02e806100c6212c2e58905081e20bc31287c11146200c95787f4881f0c7440343ef8092023c027804d1afa)) (q (ReplayFast.packedGroup 6 0x4a45d5886f19260114573433587020e6c1cf8dbd1b760cd41e392b8866f0e1c1c68dbd066e36ea0fbc4b721c501760fb805c856b07b40628e56856307ec1ce80dd10a50ab61d090e883e707cc02e421d8f1217ca0c8c3a70b8216743a587530f0615e41e68f9d043a0c62003c19123de001ca01428f85b6061c1964239893208e2137c989035625ba0d4c65307e9022604481ff26f1051e84e814310a1040e3e18201051a10a428b865304da09bc15687950bca0d2c1a387150e22051c3828e650dd2040c51f8f7505e20d8414781450d5e1bdc0d48692855b09bc13687c30b4a0c8c16d910f028e1c9c1a591e884530c4416992ba810327b404082291cb22892114c9cb1d0614943bf87d7148d003e007916c839b0ef45bb41a9839a1a9a040c3bf131218b429285170ca6020443d8429035223c44778a4515e616940d5828d04020d441588fa5278a08a40f68147051e028408186af055a32d437b87150e2205143ad8e650dd214bc88783470d261a9c15a81cc85630a340d5862d0e061c1438987d505520b447218f3b16b5051e100828d03561694214862d0d461a5435786f506c204041bc82290e061bfc39e8713091a399415482f1221e051c15881cd0a5e1aa41a3868e839b14f40e64379851e02821b0c201051a06ac2d2862d196a3e240a380a086a310a41ca838f06a10a3e03f83b106c106a6292808110f626241e9896e813f50dc34f4081939627b41df898907de21cc43a83f114ce0a3c43a8873069a168c1d4862d0a4a499c69e8c370efa1dec0d483950e961d7c1e783c906f2030c34f8f3f013e020403585df17c10a3e1f78989077e4e741a685a307520a3c20183ce851f21cc43a834d0b460ea414783c908071d1c7778e82851f01fc0d482e50c5a0e4c061809f0d5e1aac35186d505b6040c1bc87650e2e0aac147814887e30d342d183a90c5a198c9d487d50fa61d6c3a5875f20da0f3c8fa8379035201fc1c980c31e9d0fbe4c483d383564e721dfc9cb121e27b21dec25d1cb221ea1bcc429069a3584094844a86df0804146834d17763d143ca878f06464bfa1b0c42904020a3417887290efe12b2131d23703aa3d2c131425d84ba0c2403489e884bb3964768825d13ca27844f6876d13c626ec142c3a9050a08ea12eced113da278412e83610aaa0dbc3f18783137616fc2028eb112bd0dbe773836a86c30d843d887af0ef238c43d486031efe26ea1b5c9e7012626421b0d111137509763b689e2848304f428a41d389f60dba037c5d90d0e01bc8c784dd03a626a44d589af048222f44d342418c4618c47e689b483a701bc8c78633032e0d84322406f8f8209044d881d300de18cc7ca406f8bb201bc88c92e302e226a44d289af2026269a037c7c10bb21a1c12089b104ba48fc037836a86df13dc015436b935626d41b3d049134d01be343825d0c62064444a901109920d9c20e84fd00de19221b3c51506c302344d9425d89c61cac12e83670c622254728845308320d821b3cafb16222c6458f8537160509064d282410a321f044c589ab12e6269c31f876286c3100c6f742418482176497189a884bb269c82489aa848317643e0863d0482097431186310c660d8488c89b51f9a26aa1b0ca6f1632278c58a8ab9084e334a12ec687134a09741acd11902e1097622a853b04ba138c4d58363134e41244da84c91c1109061b084ed06b211542ec86870a761f044d283fb06c6090491e920d061a36f21b0c4ed0f82114c20c89a50483115429d83631c020df4120846286b311542ec868709c614ec318825d1fa2114c20c8e0106c626921a8c62b1fa6112a19fc9951a4a4a3a18ec1e9188d01e603c88e4861743bc50d43078266442a166d3510a290b0e26a86870af64e7a14cc31f1ec90a1e2df8350850b0ea4141c405208d095e14882ea847f13ec10c4235846a27a411bc069002a425211acf3b1fae463c31884550cb21f044e683ff0bba13b4239806f21fe108467e90df10fa333a116c12d212d006600c88be805700640154219803208b2104c0190a39077e00c849a83bb00648e541cf80320a120e4c0190505071600c8bb4836f006488a41b5803221920cfc0191d91065e00c8fca832b006414c417f803210e20bec0190431054e00c8fb281db00645b340cf80323e4a057c0191e9102a600c888c811f0064763408780323dda03cc0190869018e00c8f5280bf00647a3405d80323c7202dc0190f69013e00c87ca809b006403c404b9ed605c48c78e8f132626544c88483131a01267c884050eed00fe2df80ec8067047c0968cfe803f3afc4a1401d8b324eb200dc19f09e1006600d881b0032013400f801d006613f427c84d3099a205c4118811108e0eb49dd8c25015d00ce024801d009a023c00d84ed0066013c025847d0a12140c68d8d45223a341200cc04d003a132401f85af0032140402d403fa73e013200dc01d009a006c026801d007e140c710403f809e012c70e93e91c15006e27e84f9007d0066019801d00be006c00c9067021247f40bd404d82e20074026801f0c6e170c1fc805d102e018c24084830f16206a02ec03300ba017c00e910b009a007c04386570cf60fe42728f090fca1a642788481102e208c40780af1199021e02f801b098e04245df817c809b0074026883680c7398c33e4061901605bc034405d908e) (ReplayFast.packedGroup 6 0x3866e680fd027600146788d31023e03846e5815d02e6343c62b80bf287a062c22a86e111720ab479f8dbb17ba370a070cdcb1a6204ec0028cf1023e303c0ae8d0f01ea128c45c82ad070236ec6e18dcf006a03846d281ef06520c941a88d891b660acc1288d7881eb34c40028cf102ba343c0738dcd027604446de8481023e115465486cd0da205cc79f86d70e82315c03f88a522d6436c0a485ab094a08042658e6f25a236ec1b283df17ba319c9b940e1965644a206ec2b31b6629846bc40bd82ba372a056c09b1a61027e71a8644813702fc1178c5680a3140c6e5404784e609c404f40278a0a372a002c0051b9900260b68c56800b01440138da5000a343c04d84ff08da50e466281271f7a36f402387c91b860cd4056800918ad02b62b690b31b75026e028809b015a315c0618dc30a020c1a04dc09b18ae02b61a780508137009c6d28dc7025e001468780510266026c6de8475066e47948d1802901c2331485b8dc3015607dc1e38dbb05fe0cd435240aba3764ba204dc0051a1e00bc0138da51b8e04bc0238387015637ac77f86a10d5e1b1c39b91690436026c74b8cc525d208ac6ac873503e2373c2928d790a7e157204dc0271b4a371c0978387005e011c0558eff0d8e001468790e3198a468c22a809a8157009c19a409b9b8e0e1c023802f1b4a04bc84b402780a204cc013809b1af1009e16281f51802046401391be8137026c64980051a1e021402880bd01ea037405586bb015a0abc47090611b8e33146e78129072a2052056c09b1926014405680f3869e315a05ec0bb017a36246e185011ced03760f18dce815b2f04a15821b0d761bdc68b8d591862064c6e781e3038d001600280508137014404d84fb1b95026e891805080fb36ec97486b480a334c41b0807d00a203cc6e38fbb06aa026c844901b1a1e36cc056915b06e102b609680f519260c9c6c481fb056203744298dbb1b9e0e6401a91710d7602b41798d7903d20b145138d58813704546878da51a62014427680f31f76371c1aa812d00fa0d848d18cc502f2456c07a83291b12026c2418dcf03de311a08ac0511b9613b403e811b09621f0427240f387c603cca1c9185004204546d28d31181e05e486a920b07ce0ca44958d88822b303c321847281e70f8c687813700fa34c41b08c9301e636f41c68cc50062049408a901b1b660c9c6c482091b860e148eb86bb1fea0b146e780ad1af1045669880f31b7a0e34662812500620f8c6878c9301ea04dc03e83611b4a251c6d9811511c200a41638d79238a07846dd87c90706370ca1f869481e704dc02884ed00fa423a028c07d1a6203cc6de80512112343c0a783bf1926230c0928e971989053e698807d00a2422468780f31b7a371c096814f07d243541b8405181e636f403e8d3106c2369409583db1b8e0cdc1f783e922ee1e1486a91a31b764ba46e18c5706f2014439c43ef81e636f41ed8dc7066e34c403e836101ea468c1bc43db9a62369409580f31b7a01f41f18d0f029e0efe1cd917d00524612079c0f307c6343c1c68cc51a620494018836103161b7c37286b70f92370c6e791d717f6298c0f68c93072f35e41298d88871b01f48d140f380fa468c6e383871a62011c03e8361198a0de48448d0f01ca406c74692e91b96371c1c38d3106c2371c096807d03161b943a18c0f08e605c407981b3098a370c2ee8f65081a13aa1bcc3351b8e33140188d31063b04b48e4407d88da01f4326409b9b4a33140188dc701ba373c0f786a1212e1cdc97492dd20b214942ee856080fb01f404d8d0f030705846e5409b8136303c2398e97198a11b46e384751b7a0e1c0238d31025a11541b080e5091e4ba424a87730c66373c39a886f1ab103ce31992dc813701f474b8cc508da371c23a8dbd070e011c69883611f76372c0b08dcf1a1e039404d8003064e07b46d9936323c645cc974409b9b9e3314158849125d20c746ac407d98ae11b40798fbb01363a5c662803108da371c23a8dbd070e34c409683611ff6481c1628c931af201f405586bb015a373a079cd3108da371c74b818318ae04b40bc8ffb01e60de44558c9286f312c47f7938e86c3031c05f80b91b86315c8ad8c92866f0e4419b90b71b850d561ca8dce86a3039c02180c70dcd0d3e0b68dca8697435411ec3e11b9908be60780c7018a02e46e18d891926430c117823d07b50d1e6988da5025600c434f86c30d2a1b2c09b8cf101c604360828cf11a62369409582d302190cd66d281ef1b9d0bfe02380f522ee36f2075c0eb09fa370c0aac3931b9d03ae0a084a308d636f41c48dce8147173c5a385ee800300046e7400d82d2372a000c73b0e821af437c8dc318ae030c02d81fb000235640f48335068e371c662918119e203ac3c981551b66343c03f80a31b760e5c6de91d71926468c89182ff08aa50246008d65001a35e2051c6b1236d000662b8dc300b607ec051839700020484013912881471ac46e18c570186016c1a5839f1b760f1c051434b9b7a303c02d83a306963314483853111610d2e6e38dc318ae030c017812914c635e46e5834b02b2343a1a5c6bd23ae094c64940a3a36a343c002c1591b95000639d86b1018633141c0839b072e371c6dd92e902520f1c0008355069e028c2928005043645d474081e31af10d1e39d80c300b60e040f483351b8e))) (q (q (ReplayFast.packedGroup 6 0x360408a188013185432340059cb22562000c001015a000405a80091b8e001467880251b9a116c6de8027192645e48e7800c804f000405b80f2801b00040068c0f18ae060406180c109f6370c10e8d88804b000405a8009000a33c40068cc521be372c974816d18ae030c05b8dc31926141c1ce809e800300246e3800519e2003466280e3004e0094649804d1b863eec6e58001090605640b68d0f18ae21b436686d11e7e1af414f83fb235500060028cf1001a3314071811d020e00246e3800519e201346e18391001a331408e803100861b1c77f8335000a33c4021800d198a00c408e80091b8e01346e183910d8e3bfc0138dcb1f76000400181ed1b9d01366e680511b7a01340128c93004e13b40028cf1001a3314071805900ea34c486c86c11596032203ac02709da01340288dbd07324672028c04d004e13b40048dc7000a33c422d8dcd00a201661fc80091b8e003466292e9088a0e748078dcb0836353406d8e6f237205e2026c025192600246e3800519e2003466283d1009a01646de845b014d01661ee8dcc809b009c0048dc7001a3314002804d19e100966e680270012371c0068cc5000a33c4012804d890e122486f4025804e002402c8dbd0116370c7dd8dcb02b20334687802507a205b462b807500ee009c0048dc7001a33140028cf1009a038c08e803100861a941ab833309150096004800d15424354012807b18ae01f403a8356809b076c19a813d009901d6066802709da01d2045c0091b8e0014678845b01a20f842768009001a33140028cf121be40149744059804e13b400483e9011601647dd408b804e13b48e7890b18ae343c045839923f1022e6e191bb00ef00240028cf1001a331408e8dbb25d20f1c0fb405981a20e6420d40278012371c02c8dbd070e00346628027000a33c407186d280b300240068027015601460028cf1001a437c66240278012371c0028cf1001a3314071811d008611546e6845b1b7a009c08386c700a246548ba80bd1b8501460028cf1001a3314071811d004e041c36487750012371c02c8496804f00246e3800519e2116c6de800d015500260028cf1001a3314071811d181a302400484ed004e34c404d80511d1a062c36f86e10d961b0c3dc8bfd020a109c317828b05aa44d438882a903d2373a028c009004e34c404d84ed000a33c40068cc5023a00c402191c902aa01446e14027804e00266e68009001a33140028cf100ee01640458d310172373c15a81e3072d02e60458d3100120014678800d198a038c08e8c930172343c6e5810702c21b04064c2c118ad02e6a1a919a8117022c8d78c9300120034662800519e204fc96a800301a609b483d8c56811702e46e180c7011634c203bc0770116002405c8dc3000a33c40068cc501c6047402186a5070a3ef46de40778172370c69880c700120014678800d198a038c021815526c5002605c8dc3000a33c40068cc5023a010c064807707020e7c1cd8dbb1b7a373c22084491b96032c3dc8bfd08ba0abc00480d502b2343c0b68c570ada07a40f18d59144e35e206ac0b91a620abc6e78dbd1b76370c0028cf1001a331408e80310086303460480d51af2289c6ac81e901b2317206ac11d0062010c0f1942918ba1b0c06c90530209032e6e78dc3000a33c40068cc5023a00c4368800914c6231406a8d791ab236940cd8120800305b40004009818e030c0048d30819302e46e1800519e2003466280e3023a032c7ea8455021e1b4406480dd215103260028cf1001a331408e80310086016c0018dcf01920e4c13f40dd800a33c40068cc5023a00c40218da51f0e017400180c903d6055477f40cb9b96032c68780b91b8634c4063800519e2003466280e302c2315c6e684b101ba251c7db8db304aa324c07084e307a246ac35d86c50d9e0432070c00519e2003466280e3023a1154235810f1b7a1b441c2843681bb02e46e1800519e2003466280e3023a00c40218141067a03ac08884551b9e36f408786d11dfe10dc0ed81ed19263c2c6c440cb801a050c0bc8d31001a331405c8dc3000a33c4071811d0062037422a810f0da21af46e6846b1b7a475c5fd8c9303b6032c0ef40dd801a33140028cf1067a03749518fb709223e1a06ec00519e234c46d2832501b902e60028cf1001a331408e83a101c2343c073818502f2454c1e8834b192602e485c90c504ce1aec22a86c5284e0b4c19e8da481cf443469840e181c211540028cf1001a3314071811d021e1b443a086bd0742060c62b942b1926481c44480f91b7a0f441b2847f1b7503866e680e101b6510a070c3a109460cf46e78da51a62026c0068cc5000a33c402181ef01ce0d1c6dd838901c1039e6d2800d198a00146788043071e07bc1a340e185fa36f204fc23d08350036006809e817b0bf46dd409f9b9a00146788d31017a343c04f84ed01361dbc15781d31b95027e6988dcd01c202f46878dcb02e6315c04f8dc71f760d540028cf101ce115422d8dbd07ba0e641bb802922521932073c07f017e00bc0028cf1023e010c65490db0d9a1b442528f3f1dfe45ac10d826d099636240348f0c813f01fc05f802f000a33c40738dc7023e010c4f186ad243650f43b7818b08ae121404f86df239236ec36a83c3068a052c0a4868f094e080414881c1034a066204fcdc7000a33c422d809f1b79) (ReplayFast.packedGroup 6 0x202c8018a151016086c008800704e23c3400140b3816606ea05dc5b3017646ec7ad40c98b8618dc762825c817b18c432b80bb1d5e11c4235819d18624ada05dc55103e23aba05cce59002201a47df8fa7002a43ec1cf8aa2816f1554751878d003902d63288e31209e1ba2038c3131ec1004600882c3212a023472c801126b218c4264880b0eda0764187802580e229fc5788b51162e290a008d35900220094010940d03cd02be2ba8725128101ee31888bc804b132401293830b6e202ca06801126b200343b684650c3201c605e8984804b50349ac8011094a197c0e6825d075201c40129383101616dc03d80af06260f041008b6b151a3c844a040af96024e2457e407b949e4e24525407189923882008ce5900224d643b689e112fa258c4d589bf06de27fa008c7ab00e2004405784cd0a0201ea057c4bb02ae1f1203dc4c300f6055c8f7407b83ce4d6426180af02d601ec3388581097e0cec839407b8c2602e425f401180e2130c05b801102f602ec03d84c31d12079c98193591cb202d423280bd0c7216fc33e849f0c624e0c3f081c50b02000c25f8271084a259c2468958817b27a44b58a1506de26ca05dc4c3016e05ec05784bb1cb2461c27e8ab10cda1912008d359098601c400884cd03ce02ec00884fd212902ee03d92d123de057c83940118986143c25084c30a22143c0678e5926b202ec107801104223f2430f80b3034102ee26180cf26064d6472c80bd064202ea05ec211246e07541318f4b155e162425c40bb8986143c2888631270606d4132401183a2004205bc0b70976056c3e240b78986195c26780b7021218c407740b9a4c241ca05bc13b059902d698189730986396440593830b023b3c0f3895507822612059c1bd10d102be33a932b0ced01c603889cb1cb24c0c9ac887b12de26dc1b7898880e34d6450c4059a5f60d740388058815b3b544c140aba70e4b043d840a78782079a051d30304b9027e0d7822281330c4c5db40779f0a01da00cc09909a2006204bd079002e025a04cd0790bba025e26284cd1c963a24089917f0fde3c02048c0910465022e2028a488033023400c407d9f622d7a03bc59b075a170463183ff06324dd41eb83d509e213d40f680bb071208b2030c4810065016e067802304224c3c0ea85891d9e03dc26040438fa61f8481740358eba1d7c71887d3205d00ce004864c80633c1c190402b86ea0d72014c25f24160982010c08116a500260158035005604f4018802105be02bc43585f50052005c28584eb0012055c000403180563bf428080770be90086014802b027a008400b90ff1fea46b43c890ad0bea3e3442a85070a020df496e8df51c0a34046688e191ace0d4a014c02b002e10447b385f510d6016c01993430746094c12a835b005244f401890fe806700ac019803582de0002019c02b027a063c1d984110bea07ec87a805b06da3da47b5806100424bdc4f389eb137627b420989e08063191430a82ce805701ec20b841500be0084018803300f617ac01585e9002e202c00c8417247a3dcc186815105f63b447d64033804201ec20b841500be00ac01885e90bd615fc64380d702f500c603d8417082a017c00c802b0042005c019920722624cc4018857f09da090c66a80351a8233840718f511a6a01642d680a2806b386c2768d1b01ca459c01a8d031b3a37dc06291bb1e86116c7034035872a00d46748d8d0da646ec22d8d92806b07b4062807d1bf100cea05802100f6105c20a805f005600c40218032806300c401a83cb24223322021c07b082e105400b8135203639fc77d40338056388c015803303da07a40f18d4b11d635ba019c02b0086090c00c807b002e13b42ee803307ca01f4045920d0a76157c1ca838f1be1010e0218c74811700ac1f2824309da164404b8e1b25ee3cc203ec5dd237601642c885250e6642d2019c2431a8231bc6968c81072a02ec8e68f3109e646ec5e54021802e13b42ee8139015601ec20b8415082202bc02f81dd1cfe0ecc0ed81f90056006408b8f8d10aa202c90683cb0116042493c80590042027c2758e230cf6172c03e91fd0132029c0198041178e285a055c1651d2e17740b481671f4e44a4458802900420d6c04f8cef0086355c6e48dc518a636dc6488123016e0a8204fc7dd0166104452f83e90bea07ec04f40a7813200cc05380ab187a152462440ab8132029c0568c79015502b666d85491a5502ae04c870b0442146c2a48d22814f31146908d2718f20884385403399ce00cc05383950639029e62f8cf51abe36446a78d1280670e2401991c8813710540e784a10c99002625f83b3093e002404d409f8a2a0e8c0db405d893e073a004c49f09fe142402e81f300b600240a985830341026e25f80f10c2607140bd408b8272077493c9331097d01f60e4923a80f71454289802583a61f0411f807b099213dc2628fa7004901ee11f84c500f627840e984fb09ee13e426284c9168206cc84888a31622296c7d38a9b06de2e2203dc07b09a613ec10c84c913f201f427d82190992074c2178f7f0f021dfc78c87e521224f044da407d89f6086426489c880f719ec27d84f70366131400b84ea80ef172c34389130c9a17b40fd85b100ee074c12082e280ef41fc03ac30d0001016696e85f480a30a44334404d8caa22ba013c017047100965d380811721)) (q (ReplayFast.packedGroup 6 0x10bc7bf877f0fca4f0c96b8a6a811718e472c80051d7e10143ef803f0ef209c47c88a2880e3006c31c807101763afc3408f09011502ee3ef877908aa001405d8a6c80e3006c050863908aa0c4c34087df0ef201c405dc42f1efe079a055c0df267a28aa038c63906261a043f0875f08aa00140f38a971fca278200dc0a10c72194472c8005003601c4146831325da1a043ef8e4527c6259c40c842f13c1027e20385590bc501c6050801b000a01c412e800513c210bc1d48f7f27121dfc80388670b86022e4d8889507d501c622a81e680a739644b3802f1639006e22a81e7175e109c24186391cb211bc012862f1ffa1afc79192fd1d8a006c8158967064e0f141e385711dbd009672c8005004a01ac52c857d170d009672c8005146a15f458640239cb202ea009c6550b82080405540078ec2022c51c83ff148500160118631002205c400980051fa210649818e59098e001c8018024805b080432a85c107fe09c4758859f0f621edc722870125821a6c3d682eb044e0e9c1d583af065e0a5414992bd1149008e01184c72606396400980050c62202c0168053134a27644ae807112ed014e0088171000a004c72c9303005a3bac3ef8e45013e0ffc029409f92d626cc887898480a7004c0028e59260600b400881711dd61f8c3c181310ca23ac44ac90cd0322256a016c01102e227744b789b7144626242e083ff00a63ac2011c4c7000a01a40118011049e10647084023800a131c00886770b0247ac0a185970af601a41278e952606396400984e900460a2401681310d061f8c3ef87831c8a027c4ae895b12d6259c448801d12d1027e75887ad136500b64ee896f136e288c4e5820118124592011c63116c5004e00881710046001406184e9260618c45b182890cae0c3c60e802d013e396426391eb1016050c0098313144627744b785c107fe08047608eb0802700440b884e9136e26944d9895904e20ffc2cf803f0c6e26c405e801281870c3c31884c703b102fe03789a2813f131c8f74023813e0c3c0029303017e307426380cf0cee008c0ea82110af6492205fc30f0d15029e10b899c813f195c002830f0c621a2c1848c1d005a027c18989a5098210cc07b90ef135206fc2a389b0813f00440b886310cae0c3c3458309183a001401689ed0982277421980f721de27ec0df8a1f09061a14755402d8b2616241dd83b9261e0654016843b0c4100162638004809b109c315804c800b027c981800512e502860088170813f027c0028e5912a9027e747880b1c96001404f80a71311027e4c28005800a396498184c71c96202c74789b3144627dc4b583eb0c1d001674783b5098e392c00285db013e0a3432a84c71cb225bc4fd82710402035c4d089ed0142443c178830f028612fc0bf80f70b66075c50c924f143d02864b787270e4a1c1416e8fa5143e4d9450c409f9cb2029c18989610396257a002c0052606396404f8e8f146d027e98185dd01aa26da002c4c71c96004400281710b3e09c498189a90c7200fc20281e6800b4c0c002408f833e0a6c0a884af011d00ee18482710b7e00ec04f8ed50fc61e0c9478fef1319027e7f7899a807714ec138859f0b7e4ebc3f18783251e0c6401d8fef013d004e18480a1017e004a041c2710b3e16fc1008863050e0f0439791171d4e48b4041855b06561acc19740bf8b7e43bc05f82011d4e48b44b840bf931648ac4b940a1861219ec8778c1c813f2b0c78b8abc807709c42df928f03cd004e01d8013078202147f789ae8077266477387df0d2e201406c4013817e266406c859f04e218ec18a803b0b7e3b9c3f187831d620e4c3f3869b0fc21c6c382922b2286030c4188013065e17fc10181ff05b20b5c06382bd0d3e3cfc37880a1013d03660178a16817f02147f790ef15de00bc2df83b70626080433f872f127a2e8476a86ff0f5e070a017c2710b3e16fc06c83130402218c143867f07821cbc88b832f06561ebc04180bf02563ac401780a111ba434206cc0d925ae26ba06cc9991dce1f8c3c1922b002209c42df8a9f251e29ea038c27100e1021606c8084818709c42cf85bf0ca2350c0098ee70c760c5416c87e30fc2408c38287830e3617ec2ff8831044e3ac415e80c311f2198484090f881b3036c06c899881b7260487987cd1c62086c32f830d01263c2450940d99dce1f7c34b8804810b285c33d8e590612259c06d89ae80ff033410d801100fe195410080dd200639bc0b1817702ea038c2cf82710006216478680d901ce272c2028c9b1a323194667942b010a039435c86d702960ea450f80eb8b7a47c41b440e784e218c4038c3c100e2079c168864a81c7086c511831327c63c643f38ed50b0d038628c8ffe81bb285403f80cd01b7270c1e08a1881af0b4c170407f819a086c06b82710002000c4d780111e1a400c0b1817702ea036403f8405134501fe6328ccf1a322be403f80e510ad03669288eae81af2c8c5788b1d2006131c5808b0f1d061dfc42c87e527ed03360658ed1019a03540378af081ab086c06a40cd832e01bc57740cb8402032c0668f65032e0c3c4a084c70e521dfc4ff89c31d062792066c21b019a035613880d380061f04068ce271fea3cea066c0cb0402086c06689c70b5627a4146862f142a02ec50d851901a227648c78fff13ed034628c85c5035103362638a028197) (ReplayFast.packedGroup 6 0x4401080130172007c59d8b0b152a0dbc5bf401f800a16bc72c80b900b201a444a897d0c62007c011836f071626f2011c00501962e2c04c8b84803f18c472c80050cae2bac586834d035602cc6ae4013802a01c41388015004200144d580150042008c00d8013003e0354015401f800a26f4575918f04022d0c30e85bf0cfe020c37f80bb1679004e00a80210046001401d8013119e23445758b27005a007c30e403b800a17044e84013800a17dc0098af507823ac45b087b126d22182009c0050bee167c009820100de2c4c18c87af007e38c431b8611156d004e1d380050b3e004c18c87b10f5e38c40158b130ca219f430087a680570f04055401380de414418783a70b3e004a011c00500222cec5858b8107821dac5c140219da2005403592d7000a02ac0108b3f158248ac53b4021802a4b5c03580ab000a00440108b8115ae48ac54a4021802a4b5c03580ab000a280c00285bf04e20cfa00ac01525ae00aa00ac0150852028401088cd1efe1df43bf875b0fca0c4c78489b1004622540298bbb0075008601e89b7005600f40508015002200840dc800c804308040108023001900860408429144616ac1d4865304e203ac0108ba2807b1f04015402f84e20804075402b81420054214802b1efe1dfc3f2802f07a60fcc4cc8f09050a022a017c0a1005600544668005007600bc05c82850116032418b403b88523dfc3bd875f0efa1e743a5867b0c563d7c1a6939d2542087c7528899112a224a017c315133100ae01580a1002a006c017803b009229ac549918f150a14dc7c28aa50f0239bc78c83090079012689080b9130100ee06780b9155900be00a80a107a618bc2148653007600ba01ecf7500dd00ee066806b112a02e44cc8b2117463dd48538724805f005405083d300560334511402b84e2177472c80d100050086141877d1efd005600a8974803f396412580d2802b00440b88015003626f40358631061203644e583f3138e00ec1878087052e263200ac62f003626f421489a3051a007c024802b005e18c403480151f4e008433c82e9169d00be1468f65061e443c31887ff019900ae146862f085200ac5aa867916b200f4066402b84023964125859f0056035401781a3044a1bfc73293e3139500be4e58eaf005d01264d1862f002201245a280b916924dc472c824b00224c74100828d110a3e2a024c01111a62354318801f13460804146862f003626f429285a503561f0c0818f8b1b560b445a4864b00d1007e4d18011009222540118b49168a48b43b5801e8093012444a80cb00462d4c0178b508093225401ec9c700570354916801f8626020200dc0a10036030c015803d00fe18c40358f65061e007c58b80be803f00ac03588950142006c00f80c3007a18b472c807b137629340248a3280f700ac050801b018601fc7b2830f00d6225400f803d085e396403d8a41146218f4146848d015d01fe01e8081003d00f601e807f01722d4a03fc0cd1cb201fa01ece59007a01fe05c896680930a34070403d819a225400f86531f221dec05c8ba300d62c8414682dd16e500ae06180a10036007c002802b00fe031c01e8ba500920ef201ec0a10036031c0158e59018625bc00f86531f221dec217803d0efa01fc72c80bd01464b5c57240bd84e202f2063c0a10036030c015807f0042007a051ca6516462e9414682010a2e18b47358ae521de2ea431e927d0dd21c0c39287111f4a443c19185e480ff028c2928e591cde2914184807e8147007c2d980a3090618bc46b8f228147007c1d48f910efa0a0c5ba402b8186028400d801f1cb200ac0518525019a26ec5278f9107521014823877c8147028400d801f018600ac051842f0ca6031c4dd80db1f221dec389803d1cb23cec16880dd0c5a06aca0f806e81bb1f0451740db8142006c00f80c3005626ec7c88653018e10bc3bd803d1cb203545cf402b8906396401580c71ffa256c241802b018e3ff406cc0d5138d031e72c80cd12cd00ae3178483085e194c72c86570a4a16cc29980231eb603341a1802b1e464edc1448a41253e1d72061c9790142006c00f80c30172031a067c0811551031e4ba84831ffa2602061c0a1003625e400f8483085e396406380cf14fe28ac7c88ffd0ef61e04552875f0ece3c642d98e6f00463d6c1848aab068601bc31e80c2819f01244ba40c795022ab4024c4830091030e7ba8bc5089902f638287831f4a15c494740258f063ac200fc01f000a25f200fc0bd003e396400286310186177444a806b1eca0c3c4f0802515d628f458b8b3c804b109c2418631004a195414680c7162e0332063c42709063964002896714ae18f437640c3800a396405e89630c62001406680d51da22c3c44d8b16817b007c0028a9d000a2e2c5a18e5914ba00440d580bd171e101413880031e1a3d2c6b140bd800a396452e8b8b00d62c4c1b7887a803f39640028525003e0b9405e80c314ba02e403f40c3800a007c05e86350a4a115472c80cb0172148432240bd803e0b942d98e59000a195c54e85331fc21f0429c802a81774dc464f40ab800a281a00fc01f061239ba00fc005162601bc575401b8142006c00f800513c211540f3846f0172280a045c0b90046286a00fc4550172008c0f3801f083e3e42038c0051405006e00d80a108aa3964002807100d6079c055808b1532)))) (q (q (q (ReplayFast.packedGroup 6 0x275200dce311cca3c249e089d701262692008c0110036025c013808501420d044e640a18022006c04b8027010a0d044c782f512ed0216562899513c2274431d86270b8e031c81140278022006c04b8f17004e03649d089e0804f3c5c008801b004e02144c887c7002e1f7c34b87ec810b18dc28c867b0ca2189c21490750fa61f343de8e3105123b543e3830f183a084c181814327522632013c01b1336279c17a8982803702840138f1713ce189c00d80cf0142009c78b80851389028600d80ab21de0d044eb40858036422c3e68e651c620d049e089b11e2e2692013c01b0c6e02840139029134d009e0138ed50fbe1a5c05c4027852e19742e1851907a2021400d8651061e009c84583a90b4e1f343d28eef03fa0c0c0a184ad084a2392013c297210a03243d087cd1dde0a5c84280c900360abc0658011213a3fbc0ab84d3002e009c1fc837b138d02ae00d83410a76004427689cd01ba41d414b87d50f9a3bbc7188ed5061e42740a1924b2752005c4ec908501560322050c5c311cd021604280a113ca036c07040a1810a0c4c85880e2810b021405089a481c7039c78b808501c6279a073d0ef13ad038e00d90750f9a38c41898ed50fa61d7c38487d50f3a0044276867b08aa3c5c41a8609138903864ea8f17142503761a089a5139a275c06dc6371611028600d80110126005c09888c9014216843129032814340a44f2408580223c5c05089af13ca0a5c83a87cd1c62036c1879085002e3fbc06480851429028600882af1f1e189406e80a1002e26ca06ec0111e2e19ec7c787d50f3a20d43e68e3100360a5c06d830f210a032400b909d02863e3c3e68eef0faa3d5c27684550fb6182492580ab138d036e46480111daa3ad400b8a1a8037006c00880db099a13147449079189e12640a18e9723761c8c52a89a681b700444f086170c4e31c406e401b855e004406d89e10c4e006c06ec0171405006e2df859b003640ca06dd2a50021031e2d389be8023004406380b90f9a38c406e80da81bf3c2449340dd855e3c241b589272052024c46440db818e02e43e68e311dde004406d8f0927864f5c1b540db81721f347188f092786110a06cca010f8e2652063c01125e605c405c87cd1c62031c72493c301ab1f3471887d50ea6263c4c68f090b8e40244cd835f2041031e0a88010817341d482d89788023004406a87de802305c406c80b900223bb406387cd1cca4f044d583411349004633d8c1d1182004206cc67b01b230741898f090c21036676a8eeb01b2189c83a87cd1cca036c4eb89a5244e43bc4c740db9c923c5c0a189b1213e260a06cc9e71e2e273206ac69720ea269c4bc8313123502e605c89e10c2e280476b9074817302e42b987df27ed034e168864c81a3024c4fa40cf855e0dac4e2842910664272065c56f0b8638dc1b5408b92be032c4b080c912de022c3138fcd12b5032e064896f0196166c134819712d5032e4af80c912de022c33387d30c9e189c2148d6d12ba137c06789570196417c778829112b1033e064868d12dd032e78b8968819319ec4b780c912ae257c83a87cd1c624f0a064c96f019625ac4af86270192301c189863712b2024c4b440cb92b625bc2d386670f9a38c47848f6312d1022e4b1808b01960a644b540cb92be033c4b0808b01962f344ae84dd0d19033e983808a819b050c80a408b92ae3b4406587f10fe625643df8291019a256c2d3908b0faa1f4c3e687d90e961c4c732869b2522095c0a182071c9225544af895d0c520b4c863802306720d2472f808b065503364ab8ed112b2258421e895e819717641ac40c98b164eaa063c6650cce17e481640c38b3a4b1a026c517009903063138035089d02f64168fce8177246c3ef90bd1e2638f2007c941065a08140c3800e81731de434b85668167267400f89e913ee029c95640af832200f2055c7830e0a09c42bb856f075a0ec41138eb108123b0a051c55512423aec81d40a187a21f543ce875b08aa3bb44d885552212150c2a2852b06ca1bec68b409985164aaa045c1e5005501464ce89e9003e26cc4b580a70c4e0142043c64f20c500160028844810700144204081800a2b7203fc00513f101ee00289da80eb00144cf4071800a2812037c00513d501ae00289b480d3001450e4059800a0c32029c005130d01260028a9a807f0014265403d800a272201dc00512d900b60028a16805703047a74025800a269c4c8897913d62aec4f6401f800a288200dc637124d005600289ed13c20d044f54013800a01d2008c005140a281c4d587d11329001e51280059cb2001c009896b002a004c72c819712ce256c0098e5912be00540098e59000a44844b14007800e004c00f4007802a00443b580131cb200144b185dd003600540098e590022194c8c78419000e307c4ad895d0322496a00dc01b1cb2004c4b0402385b649da00ac013002a007e72c895e802b004c72c800512c600540098e59002205c44ad88cd0626163496b8958802b004c72c896e8027004c00a89ed0026006c4ef8013002208d44f140158036004c00f8015004600144f08313004a3c643f388c0804b0c4c100800513c20bac30589331375008e002825d160208dc57e402184020c4c49988c10c16432200fc013002a16fc00289e113760ea4202802504750056009801113c5004e00a801b000a) (ReplayFast.packedGroup 6 0x1f8c3ef87e70e0a1e0c722869b01f6002c0248041005a16d400385bf00d63a9c2bb863b062a3ad43f3869b000a1f8c38287df1c8a1e0c07d800b041609ac3f0871b0e260a4402982d305764fbc0df910104c200a403485db0452091c00d862f03461e6c86f82a6808300bc00380750c760c540198eb50fce1a6c03580050fc61c143ef8e450f0603ec0058049041609ac3f0871b0e260a44190805305a64fbc31682a9037e068c13c8040809301d401980070b7e46340294033800e01d40358291005e0c54190804900d2170c76a8ea703fa01940194049800e18ec148831525da1c6c04581bf1ede014a020c029048d009e91f802705a2023432640278cf602ac0598049004e010430d89bb1f9a2a241698acc809302ac33d89e100820124169808081c71294140401fa672007a013c027003d00ce019801e8013002400f407d80fa007a070c299003d037691e801e81b71e5c00f4017802e007a020c041003d036612d801e81af092400f405580aa007a067c3d9003d032e0d8801e819309ec00f40c790aa007a059c197003d02ae9d2801e814f2d7c00f40a19696007a04dcf63003d023e7df801e81173e3400f40878b9e007a042c5cd003d01ee2e5801e80e716c400f406d8b5a007a031c5dd1c4d017613e801e80af17c400f405182a23b44503814313da4ea44e54043860a023a00fc9e9003e02e43e68e650fa620e441e805d05ca189c3278057014e267482b82570522081410380431436417c214842d0856487a021c06300ae007c021805d05ca014478b801b138e222c0d3833880af018c02b801f01721f3477793070299018e00f80b90fa6017417289f70166261414692c506150186213913480af007c31386650f9a1f4c3b380571445017600f89b30fda1f4c3e6876700ae3b445114057803e189c00889f7084e38c431c801f1dee02d49e18f09061e0a244ce810b1435010e0b8804300ae48fc4fb405780863b444d984550f8202ca021c01f0c4e288c008907513ee1f349d886391c6239945018fc1098a006c07693eb2536165c4d983eb02860bbc9e64035864e40f2019c3150fc21f9c38d869b11420cac0df826b1df5001e01780068017022c01d40098002017c004803309fe3882004c0170002017c01a880d101226f42bf84ed1a8a26ec3139075084e1f4c3af80570006010ca0080c50012190c00584811c463414227844b03da04741c791c880af015c004814100b9015e000805f00ae01cc036806080bf05bc10c4035800200d4021805f00e601b40c680618136018a02fc001006a015e021805d0065010e6d68003065248846a240358afe00243218141093e015c96880430bea4cc4a0584170a1213f473f805f28022e4c77e8034808706d40e29072806b410499c8b4b24fd00be3e08ed100ea00f42ec8035003e01ac02193cf02e21014017841900c24b8c038406585a6014a030c4a5007e384a017c035003e00f403785d900ea01ac02193cf02e2101414886550b3a137c78b80690a3218fc05b802d0c66018403883a9085200bc01d80530c5e38a4829874903460fb4825402f8caa16740174061806a007c01e806f0bb201d40358043279e05c42028f1700d202dc0168659076a409c01d805304e2035a021c06f0522195401e8035003e01fc0468641084e010c0b884830dda3e9c016404380de109c01a801f007a16742ec8f6b2232006c03883fd26ea38bc3be87810ea63c641658f75178100d614c803500e2010c03f8ed100d601d401e8f910f0248f478c8f750075010e0298efd09be006c01a807100de3e143bd871305323b44035828d032e00b403a82d30bca48f401d4035806a0bdc03f4035807a009c0b881971d1e00b400d901300dd009e9d28071032e01bc016803d00c23ff2011c59b0e9a210a00dc01b0046277200dc07b006a27349d587cd1c62006c2ea4023804e273c3e0898f139a109c03d803527561f3404280230c9e25dc032913512ba0c1460440278046009c26d8ef0804f010c01380350bba093c20c803f1b7d01964c7807b006a27349d587d30e2602144bb8b0505a6431c6d380870346275492a89d6808727344e8842900f600d49d587d3010a008c32787c1060a263c582895d12ee417c1698da713ae21644ea403580f6276401a89cd0022277417b8197057e274201ac9d9139e2734213802702e2120c05089dd0c72021403d80430ece117c1af8035276e0d0c7df806513aa2b844eb40a1804e05c403d89cd139e02e43e9875f032e27547f289b8810b031c03d402392ee01ec0138171139a41d43ec869b0f9a39943e9871b0e261f543a58627010a27744d2828d004602844c78311087a095c95780992522181c72e85690aee081c4ae8101031226e4055863f13ae222c4ea9049069a435c1e740ab86220fdc86d82ba8143273403d828d20ea1f4c87789d7258a273c98389d1209226e2013c07b0142263c01389a5015627740639226815702844c78027134a0a4403d905126b639f44e78641223227442b289cc804f2734050898f00f6009c4ec8627264e1f347188ee71da22772050c07b004e27642cd80a1015627740988093119227343139032818f189c4e640ab86364142050c0850f822772042c9a512ee01ec1648011139d009e4e68017139e26e403d86271da6109c3e9875f006612049e5844b042a)) (q (ReplayFast.packedGroup 6 0x3c01080011c96008a010c00521e61f4c2cd828d0c520084014c0050c9e287c4fd82dd13d9008e26284cd1d12016c0a1830f213d008618982c91db227d200ec007004e0004009800b0416006432d800f05ca008400d83b50bb619bc5ca8231000648dc00e802306fe49341b9803107d202a4058804e804700142cd862904b2008c05e8f591395007600290f30faa1e0c2cd86290bc243bc011801d1eb22862011c28d000a18a450f82c9062600b44fa4021800a18a401089cb21de008c50f83430146439c50c40278f82003a012c59b080a4a3c05e83c9079a09d401e4007801e004c0058025063e01740034025800a00a400c8013001601cc002862904162d3400d80211396169c7e787d50e9647cc1a1808f13da4d5450c4021862602ea00cc00f05ca001400c80e11312305c4ba908b0f9a38c404d80ac8033006400288050f9a38c400784c50f8200142cd82e51312305c75a85f90c0a18e480b928312f5006600288050f9a1f5400780250c0e00642fc85ff224a0082012c005100a1f5400783130042146487789828033001440287cd1cca1f5400786070032050c176860525e200860b880050c9e008200cc171000a20143ea800f0c9e006401c802193120c7c8c9897500362a0c0c8401982e2003c009800512f64c1c724898900360a944ba400f8026002c002801f00560c4414892df0ea200943328607202a1f543e987cd02861d2c3898e651e2207f42b48571001e12940528171004200645a68975053a006a010ce651e22081410385710ad24b7c3d887310e320a44188864f05a639741478099218e14b419580c501ca07940a586d90dba1b6c36286f30e1e041c0d6827700c2027c86d8eff008a0ada00cc5810b6a4c144c08979009a25ea007c005003e19943e68eef004a00ac18882e5001e05c4013935b20a2000473e805f1b5a3dac0049131003623a400c8d051c3625f44bd84571e4d003e002802b003e19943e68e651e22081c2bb85710ad20a441889015004a4b7c3d887310e32004c0058033001e0374010928f12e900862b4800500420ca44ba84050f9d008613987f70ff215dc2b480050cca1f543a5832d018a061c4ba803b008200841e4803d871e011a007c02b000a004c00f831125be1cc414890150cca1f347328f110ad215dc1038033028a4d9c2768eef0fa61c4c3ea874b0c0e1ec43c387510e32002c32782d31cba0a3c04c90c70a5a0cac0c281e5007a010440689bd01ba01dc00d8f17138a18fc82f8e290862003a020c03b222500f607f8143013a00fc0bd403b818a10142009399057a1bba019c0050cca1f4c38987d50e9625f440e882105a639741478099218e0cac06280e503ca435c0a586d9137e1a8c20083cc804b001400f802b244e00944fd8e6d084e27b2012c02b0622001400f92df0e62489c4c482d3065609ac17283210e320a44009800b004a006c10585db04c206fc15c863f1e2e287a016c0cd1c9100960158311000a007c96f8731244e2624169832b1cba03141728291002600b4252809702e2009483a90150faa1f4c3e6874b0e2639941558f11139603942b490d71cbd00b60158005003e489c503860d13d900ae0028971005626841648011132500ae009800b01ba0b94016899326b605c44b88013000a166c879804b0faa1f343ec801b20a21d2c3c18e650d360c3c9a68319128207b42bb8207051e2634002859b02e21ff440089911cbe030c015402d92e2001422a802d21e6012c3ea87cd00361d4c73285c120a2176418789410aee00640b883ff07aa0d7c1b1854b13350066002859b003e0a3480b814321e61f6434d87d30e26023432c8013001613b4013832d06560aac0008185018a03fc072805f003205ec746809125ed00b600980dd001500a60048170804315c42b48005095202f400d8f6b02e1007e002862717ad005e00480048027086c1728012800f196c043807301ae015a002c0010042001400386510626433400b802900fe007c29193d109b205c4122801b07fe02ba00fc017005201fc002801f076a0ee41dd801b007a06541fe806f05f200b405b90ef00d1005e01082e5000201641058053051a001c18980050cb6007c04d80a1019201a41dc83bb007a006c31b819500524494037807f0e8e005c17c817126c200b2014c053000e00845d7806e804301ac0028151213a007a002c01f000e01c40148033002e05c4002802100d60a5c0378305041a40fc04a8300804300a4019801702e201c4003831300de233401e4005800e00a40198017003e026c0348f090fbe1de43f185c30a3200ec0b88071000a020c01e865107523dfc2d580211df215e40748431011100ce038801f000e16fc01e803300760f04035806f012623247624033803e00cc958806a8067001c189803d00e22ef4037402980e200a41d4803c805301fc038801f000e4e2480385c3013601a200fc075003e00b4037802900fe109c0198052805301bc00f802d005201d4003831500a600cc2148071254a05c4980803d0036168c9aa8ea11dd500ce003863b0ca21eec3ef8032805f4d8400d401f803e00bc01d800700ea48ac029401f805e00a403a8053003e07c40634033a786001a00fc087042601b4003808b00d2170c8c6826b003e01f406d402f80020c14014c02f00ea001c18a863b000a01ac19080331d6a) (ReplayFast.packedGroup 4 0x844d090c703460a2c0008305001609bc1388a19000618cc92a806300523fd43254021802a007400280512139007600a800500420c5400e8629180e18e431b8011002d00760108315002a00144b880931192007460340219026001200ec62712f10056002859b000e25cc3148015136e16fc03380111351006600c87cd1c62001c78493c31362026c4c54019800a001c83a89a6802f03444c94015800e02fa009c007000a26ac1b389a2801f001405c89ed0f9a10a47778f270036015400680cb00f1001e00787c1000e001400980170b7e1d3c31b8639001e005487789f4802b004400240078026001c002805f0001001e0038a07109221340098005001e262400c828d20b627ec3e684991dde0074269801b1f0a005200ece1b000a416c3ec869b0fa61c4c31484ed0a1e034c0c2800905560cc4094827304ea4b247114019885e001432789890c520a3482d87d324fa4afa009c00700320934007800700422624503801d0032004c005828d000a05c482d87cd1cca082c3ec869b1dde1f543c1874b0c522124426864f1c4241740718eed1396287c2d383a91efe008c1478563004a01cc02e80ce80470c3c17391f101b100860b88005062615cc05d897c803b309400cc03f000f003c877801d02e2131401380050032001c87987cd1cca))) (q (q (ReplayFast.packedGroup 3 0x1e0028001001205c4009801113da41d43e987130faa1d2c4c48007136e003400f92f31342272c86381a3018e4c040178a18801b004c00f8001000a00240b8800701721f4c3e6875f0e263bbc00a89b7131227b4503800d0cba3e14036808f018e18cc00d8343034602149db90c713f6268414b817d001e165458d83a5028d0056002800101721f34718801f000e00449e18f09002a006471d80de802b005c4d4400d802600345034013800200140048171000e02cc76889af134e004c0028f8f0fa61d7c000807b000e4b8c4d48fe51345000e00289bd13e600dc4ef4001800a0054768801d131218a487987d30e26) (ReplayFast.packedGroup 2 0x1b406381a3218e0014000800902e202e4007800d04264bcc5a680d4801701cc02180a68007001405c87cd1c621f4c3af87d50e0a002c134800300ce18e477b85710b864f0c1b58427215e00d405a82a30449003e0038013003e0004002800902e227b44fd907509061f4c3af93b70686023c50c93cb1395)) (q (ReplayFast.packedGroup 1 0x4002800902e225e44bd9075084e120c31c87d30f9a03043b38e3108c24f0c9514003801e001c006801f00020014004817101721f4c389800b0006) (ReplayFast.packedGroup 0 0x4007800500060062002c00f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26442 : (runProg 6 (evenMask 217) (s26442,get4 s26442 0) p26442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h79 h87 h90 h96 h102 h106 h116 h123 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26442 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4063 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R (R Z5031 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2041,(R (R Z6490 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u57 Z2920 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4277 u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1218 87),(R (R Z5362 u90 90) u102 102),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2242,(R Z6942 u46 46),Z2242,Z2242⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z450,Z4552,Z450,Z450⟩,⟨Z1498,(R Z5547 u106 106),Z1498,Z1498⟩,⟨Z2489,(R (R Z7287 u46 46) u47 47),Z2489,Z2489⟩,Z3528⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4946 u15 15) u79 79) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R (R Z7627 u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4091 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z5052 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2081,(R (R Z6670 u64 64) u128 128),Z2081,Z2081⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4311 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1282 u90 90),(R Z5399 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u124 Z2287 124),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3352⟩,⟨⟨(R u4 Z554 4),Z4633,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5576,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7404,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩,⟨⟨Z859,(R (R Z4965 u15 15) u79 79),Z859,Z859⟩,⟨(R u68 Z1862 68),Z5855,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4113 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1120,(R Z5133 u102 102),Z1120,Z1120⟩,⟨Z2145,(R (R Z6778 u64 64) u128 128),Z2145,Z2145⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z346 4),Z4405,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1370,(R Z5446 u102 102),Z1370,Z1370⟩,⟨Z2347,(R (R Z7117 u64 64) u128 128),Z2347,Z2347⟩,Z3412⟩,⟨⟨(R u68 Z592 68),Z4689,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,(R Z5685 u102 102),Z1706,Z1706⟩,⟨Z2633,(R Z7479 u46 46),Z2633,Z2633⟩,Z3645⟩,⟨⟨Z919,(R (R (R Z4995 u15 15) u79 79) u102 102),Z919,Z919⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u53 Z2809 53),(R (R Z7757 u30 30) u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4154,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1177 87),Z5174,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2212 u47 47),(R (R Z6868 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z387,(R Z4494 u102 102),Z387,Z387⟩,⟨(R u124 Z1430 124),Z5494,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2448,(R Z7198 u46 46),Z2448,Z2448⟩,Z3470⟩,⟨⟨(R u78 Z687 78),(R (R Z4912 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1777,Z5731,Z1777,Z1777⟩,⟨(R Z2692 u60 60),(R (R Z7551 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3712⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2012,Z6294,Z2012,Z2012⟩,⟨Z2878,Z7797,Z2878,Z2878⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4073 u15 15) u79 79) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1044 u23 23),(R (R Z5036 u15 15) u79 79),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2052,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2052,Z2052⟩,⟨(R u57 Z2927 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4289 u90 90),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1235,(R (R Z5373 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2253,(R (R Z6970 u64 64) u128 128),Z2253,Z2253⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4568 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u78 Z1536 78),Z5555,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2498,(R (R (R Z7292 u64 64) u116 116) u128 128),Z2498,Z2498⟩,Z3534⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1828 4),Z5826,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z5080 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z277 u102 102),Z4340,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1310 u30 30),(R Z5407 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7042,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3359⟩,⟨⟨(R u4 Z561 4),Z4648,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),(R Z5656 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,Z7428,Z2581,Z2581⟩,Z3595⟩,⟨⟨Z879,(R (R Z4970 u15 15) u79 79),Z879,Z879⟩,⟨(R u53 Z1879 53),Z5865,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4117 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z5144,Z1126,Z1126⟩,⟨Z2156,Z6788,Z2156,Z2156⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z353 4),(R (R Z4473 u102 102) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1389 u123 123),Z5456,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u78 Z2390 78),(R Z7148 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3420⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4702,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1723,(R Z5689 u102 102),Z1723,Z1723⟩,⟨Z2658,(R (R (R Z7488 u64 64) u116 116) u128 128),Z2658,Z2658⟩,Z3674⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5000 u15 15) u79 79) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1945 u46 46),Z6078,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2833 117),(R (R (R Z7764 u30 30) u46 46) u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4166,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1181 87),(R Z5319 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2219,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u1 Z405 1),(R Z4500 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R (R Z5522 u102 102) u106 106),Z1464,Z1464⟩,⟨(R Z2452 u79 79),(R Z7234 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3477⟩,⟨⟨(R u78 Z691 78),(R (R Z4916 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1789,Z5752,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R (R Z7562 u46 46) u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3721⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2021,(R Z6342 u116 116),Z2021,Z2021⟩,⟨Z2895,Z7803,Z2895,Z2895⟩,(R (R Z3898 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4080 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5041 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2064,(R (R Z6597 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u121 Z2932 121),(R (R Z7837 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4294 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5382 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2265 u60 60),(R (R Z6997 u30 30) u46 46),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3319⟩,⟨⟨Z517,(R Z4588 u106 106),Z517,Z517⟩,⟨(R u32 Z1554 32),Z5564,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2504 u128 128),(R (R Z7369 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3563⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4956 u15 15) u79 79) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1836 4),Z5837,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z7668,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4101 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R Z5103 u102 102),Z1107,Z1107⟩,⟨(R u57 Z2100 57),Z6719,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u87 Z323 87),Z4362,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1348,Z5420,Z1348,Z1348⟩,⟨Z2325,Z7071,Z2325,Z2325⟩,Z3376⟩,⟨⟨(R u68 Z574 68),Z4672,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5664 u102 102) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2606,(R (R (R Z7452 u30 30) u64 64) u128 128),Z2606,Z2606⟩,Z3615⟩,⟨⟨Z897,(R (R Z4974 u15 15) u79 79),Z897,Z897⟩,⟨(R u53 Z1891 53),Z5974,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),(R Z7736 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4126 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1160 87),(R Z5156 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2161 u46 46),(R (R Z6828 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z367 68),(R Z4483 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R Z5472 u106 106),Z1394,Z1394⟩,⟨Z2430,(R (R Z7167 u46 46) u47 47),Z2430,Z2430⟩,Z3427⟩,⟨⟨(R u78 Z635 78),Z4714,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1735,(R Z5694 u102 102),Z1735,Z1735⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7518 u46 46),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3682⟩,⟨⟨(R u87 Z944 87),(R (R Z5004 u15 15) u79 79),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1977,(R (R Z6100 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R (R Z7775 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4184,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),(R Z5336 u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2226,Z6904,Z2226,Z2226⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4511 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R Z5528 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3489⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1802,(R Z5773 u106 106),Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z7576 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩,⟨⟨(R u68 Z999 68),(R (R Z5022 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2026,Z6378,Z2026,Z2026⟩,⟨(R Z2908 u116 116),(R Z7808 u46 46),(R Z2908 u116 116),(R Z2908 u116 116)⟩,(R (R Z4049 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4086 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z5046 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2077 u102 102),(R (R Z6626 u64 64) u128 128),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2941 121),(R (R Z7843 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4299 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),(R Z5393 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2274 124),(R Z7023 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3337⟩,⟨⟨(R Z544 u79 79),Z4625,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u87 Z1590 87),Z5570,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3574⟩,⟨⟨Z833,(R (R Z4960 u15 15) u79 79),Z833,Z833⟩,⟨(R u68 Z1851 68),Z5842,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4105 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R Z5127 u102 102),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z339 4),Z4385,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,Z5424,Z1363,Z1363⟩,⟨Z2342,Z7084,Z2342,Z2342⟩,Z3384⟩,⟨⟨(R u68 Z586 68),Z4678,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R (R Z5671 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7470 u46 46),Z2611,Z2611⟩,Z3635⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4991 u15 15) u79 79) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1914 117),Z6006,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2805 u102 102),(R (R Z7746 u30 30) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4142 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1165 87),Z5168,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2197,(R (R Z6855 u64 64) u128 128),Z2197,Z2197⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4489 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1400 32),Z5482,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2438,Z7188,Z2438,Z2438⟩,Z3445⟩,⟨⟨(R u78 Z682 78),(R (R Z4907 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1762 u106 106),(R Z5704 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2678,Z2678⟩,Z3692⟩,⟨⟨Z967,(R (R Z5008 u15 15) u79 79),Z967,Z967⟩,⟨Z2005,(R (R Z6230 u64 64) u128 128),Z2005,Z2005⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7791 u46 46) u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4254 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1209 87),(R (R Z5356 u90 90) u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2238 u123 123),Z6917,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3209⟩,⟨⟨(R u65 Z430 65),Z4529,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,Z5538,Z1479,Z1479⟩,⟨Z2482,(R (R Z7277 u64 64) u128 128),Z2482,Z2482⟩,Z3503⟩,⟨⟨(R u78 Z699 78),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1814,Z5795,Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩,⟨⟨(R u68 Z1010 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4059 u15 15) u79 79) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4064 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1033 53),(R (R Z5032 u15 15) u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2042,(R (R Z6491 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u57 Z2921 57),(R Z7823 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4281 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1221,(R Z5366 u90 90),Z1221,Z1221⟩,⟨Z2243,(R (R Z6945 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z456,(R Z4560 u106 106),Z456,Z456⟩,⟨Z1499,(R Z5549 u106 106),Z1499,Z1499⟩,⟨Z2491,(R (R Z7288 u46 46) u116 116),Z2491,Z2491⟩,Z3530⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1822 4),Z5822,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4092 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R (R Z5053 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2082 u102 102),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2946,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z251,(R Z4312 u90 90),Z251,Z251⟩,⟨Z1296,(R Z5402 u90 90),Z1296,Z1296⟩,⟨(R Z2290 u106 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3353⟩,⟨⟨(R u4 Z555 4),Z4642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1611 32),Z5583,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨Z864,(R (R (R Z4967 u15 15) u79 79) u102 102),Z864,Z864⟩,⟨(R Z1865 u116 116),Z5856,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2759 53),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4114 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R Z5134 u102 102),Z1122,Z1122⟩,⟨Z2150,Z6781,Z2150,Z2150⟩,(R u124 Z3094 124)⟩,⟨⟨(R u4 Z347 4),Z4406,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1373,(R Z5449 u102 102),Z1373,Z1373⟩,⟨Z2377,(R (R Z7133 u30 30) u46 46),Z2377,Z2377⟩,Z3413⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨Z1712,(R Z5686 u102 102),Z1712,Z1712⟩,⟨Z2634,(R (R Z7484 u46 46) u116 116),Z2634,Z2634⟩,Z3647⟩,⟨⟨Z926,(R (R (R Z4996 u15 15) u79 79) u102 102),Z926,Z926⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4157,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1178 87),Z5177,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2215 u47 47),(R Z6870 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4496 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5501,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2449 u79 79),(R (R Z7201 u64 64) u128 128),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3471⟩,⟨⟨(R u78 Z688 78),(R (R Z4913 u15 15) u79 79),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,Z6302,Z2013,Z2013⟩,⟨(R Z2880 u64 64),(R Z7799 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5037 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2053,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2053,Z2053⟩,⟨(R u57 Z2928 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4290 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R Z5376 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,(R Z6978 u46 46),Z2255,Z2255⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z493,(R Z4573 u106 106),Z493,Z493⟩,⟨(R u78 Z1546 78),Z5559,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2501 u128 128),Z7295,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3546⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4952 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4096 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R Z5084 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2091 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4345,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1311 u30 30),(R Z5408 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7048,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3372⟩,⟨⟨(R u4 Z563 4),Z4652,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5657 u102 102),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2582,Z7429,Z2582,Z2582⟩,Z3596⟩,⟨⟨Z882,(R (R Z4971 u15 15) u79 79),Z882,Z882⟩,⟨(R u53 Z1883 53),Z5954,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2763 53),(R (R Z7728 u46 46) u116 116),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4118 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R Z5148 u106 106),Z1127,Z1127⟩,⟨(R Z2157 u46 46),(R (R Z6792 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩,⟨⟨(R u68 Z361 68),(R (R Z4476 u102 102) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1390 u123 123),Z5462,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7151 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3422⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4703,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1726,(R Z5691 u102 102),Z1726,Z1726⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7508 u46 46),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3675⟩,⟨⟨Z941,(R (R (R Z5001 u15 15) u79 79) u102 102),Z941,Z941⟩,⟨Z1947,(R Z6090 u47 47),Z1947,Z1947⟩,⟨(R u117 Z2834 117),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4170,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5323 u90 90),Z1182,Z1182⟩,⟨Z2220,(R (R (R Z6883 u64 64) u116 116) u128 128),Z2220,Z2220⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4506 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5524 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2453 u79 79),(R (R Z7237 u64 64) u128 128),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3481⟩,⟨⟨(R u78 Z692 78),(R (R Z4917 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1796,(R Z5757 u106 106),Z1796,Z1796⟩,⟨(R u53 Z2726 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3722⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2023,(R (R Z6346 u64 64) u128 128),Z2023,Z2023⟩,⟨Z2901,(R Z7804 u46 46),Z2901,Z2901⟩,(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5042 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2066,(R (R Z6600 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4295 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),(R Z5386 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u60 60),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3321⟩,⟨⟨(R Z540 u79 79),Z4589,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1557 32),Z5565,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2505 u128 128),Z7378,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3566⟩,⟨⟨Z811,(R (R Z4957 u15 15) u79 79),Z811,Z811⟩,⟨(R u4 Z1837 4),Z5838,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R Z7669 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4102 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,(R Z5105 u106 106),Z1110,Z1110⟩,⟨(R u121 Z2121 121),Z6725,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R Z329 u79 79),Z4364,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1349,(R Z5421 u106 106),Z1349,Z1349⟩,⟨Z2330,Z7077,Z2330,Z2330⟩,Z3378⟩,⟨⟨(R u68 Z577 68),Z4674,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R (R Z5666 u102 102) u106 106),Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R (R Z7460 u64 64) u128 128),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3619⟩,⟨⟨Z903,(R (R Z4975 u15 15) u79 79),Z903,Z903⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4130,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1161 87),Z5157,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2162 u46 46),(R (R Z6844 u30 30) u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z371 68),(R Z4485 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1395 32),Z5476,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2432,(R (R Z7168 u46 46) u116 116),Z2432,Z2432⟩,Z3430⟩,⟨⟨(R Z651 u79 79),Z4732,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1736,(R Z5697 u102 102),Z1736,Z1736⟩,⟨(R Z2665 u123 123),(R Z7523 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3684⟩,⟨⟨(R u87 Z950 87),(R (R Z5005 u15 15) u79 79),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1984,(R Z6162 u116 116),Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R (R Z7781 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4185,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1200 32),(R (R Z5352 u90 90) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2228,Z6910,Z2228,Z2228⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4512 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1474,(R Z5531 u102 102),Z1474,Z1474⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7264 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3491⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1803,(R Z5778 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2731 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩,⟨⟨(R u68 Z1002 68),(R (R Z5023 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2027,(R Z6390 u47 47),Z2027,Z2027⟩,⟨(R Z2909 u128 128),(R Z7810 u116 116),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R (R Z4051 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4088 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5047 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z2078 u102 102),(R Z6642 u47 47),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2942 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R Z4305 u90 90),Z225,Z225⟩,⟨(R u121 Z1277 121),(R Z5395 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2276 124),(R (R Z7026 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3339⟩,⟨⟨(R Z545 u79 79),Z4626,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1592,Z5571,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z4961 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z5845,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4106 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,(R (R Z5128 u102 102) u106 106),Z1117,Z1117⟩,⟨(R u121 Z2128 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z340 4),Z4389,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1364,Z5427,Z1364,Z1364⟩,⟨Z2344,Z7087,Z2344,Z2344⟩,Z3385⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),(R Z5680 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z7473 u64 64) u128 128),Z2613,Z2613⟩,Z3637⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1917 117),(R Z6022 u116 116),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R (R (R Z7747 u30 30) u64 64) u128 128),Z2806,Z2806⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4144 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1169 87),Z5170,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2198,(R Z6859 u46 46),Z2198,Z2198⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z378 68),(R Z4490 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1406 32),Z5483,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2439,Z7190,Z2439,Z2439⟩,Z3446⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5707 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2679,(R (R Z7538 u64 64) u128 128),Z2679,Z2679⟩,Z3696⟩,⟨⟨Z970,(R (R Z5010 u15 15) u79 79),Z970,Z970⟩,⟨Z2007,Z6238,Z2007,Z2007⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3880⟩⟩,⟨⟨⟨Z175,(R (R Z4266 u90 90) u102 102),Z175,Z175⟩,⟨(R u87 Z1211 87),(R (R Z5357 u90 90) u102 102),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2239 u123 123),(R (R Z6931 u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3211⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨Z2484,(R Z7279 u46 46),Z2484,Z2484⟩,Z3506⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩,⟨⟨(R u68 Z1013 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2032,(R Z6438 u47 47),Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4060 u15 15) u79 79) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4066 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),(R (R Z5034 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2044,(R (R Z6492 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2922 57),(R (R Z7827 u46 46) u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4282 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1224,(R Z5369 u90 90),Z1224,Z1224⟩,⟨Z2244,(R (R Z6958 u64 64) u128 128),Z2244,Z2244⟩,Z3257⟩,⟨⟨(R Z461 u14 14),(R Z4564 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u78 Z1534 78),(R Z5550 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2493,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2493,Z2493⟩,Z3531⟩,⟨⟨Z758,(R (R (R Z4948 u15 15) u79 79) u90 90),Z758,Z758⟩,⟨(R u4 Z1825 4),Z5823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4093 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R (R Z5056 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4322 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1302,(R Z5404 u90 90),Z1302,Z1302⟩,⟨Z2295,(R (R (R Z7036 u64 64) u116 116) u128 128),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u4 Z557 4),Z4644,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1612 32),(R (R Z5653 u102 102) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,(R Z7407 u46 46),Z2560,Z2560⟩,Z3593⟩,⟨⟨Z865,(R (R Z4968 u15 15) u79 79),Z865,Z865⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4115 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,(R Z5137 u102 102),Z1124,Z1124⟩,⟨Z2151,Z6786,Z2151,Z2151⟩,(R (R u124 (R (R Z3099 u116 116) u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1375,(R Z5453 u102 102),Z1375,Z1375⟩,⟨(R u78 Z2378 78),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3415⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨Z1717,(R Z5687 u102 102),Z1717,Z1717⟩,⟨Z2635,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2635,Z2635⟩,Z3651⟩,⟨⟨Z932,(R (R (R Z4997 u15 15) u79 79) u102 102),Z932,Z932⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨(R u53 Z2818 53),(R (R Z7759 u30 30) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4158,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1179 87),Z5189,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2216,(R (R Z6873 u64 64) u128 128),Z2216,Z2216⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4497 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨(R Z2450 u79 79),(R (R Z7214 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3472⟩,⟨⟨(R u78 Z689 78),(R (R Z4914 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3715⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2014,Z6318,Z2014,Z2014⟩,⟨(R Z2881 u64 64),(R Z7801 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4075 u15 15) u79 79) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R Z5038 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2055,(R (R (R Z6567 u30 30) u64 64) u128 128),Z2055,Z2055⟩,⟨(R u57 Z2929 57),(R (R (R Z7832 u64 64) u116 116) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4291 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R Z5378 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2263 u60 60),(R (R Z6981 u64 64) u128 128),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z514 u15 15),(R Z4584 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5560,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2502,(R (R Z7342 u64 64) u128 128),Z2502,Z2502⟩,Z3548⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1833 4),Z5831,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7663 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4098 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,Z5094,Z1104,Z1104⟩,⟨(R u57 Z2093 57),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z303 u15 15),Z4346,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1313 u30 30),(R Z5414 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z7067 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3373⟩,⟨⟨(R u4 Z564 4),Z4656,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5661 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2583,(R Z7430 u46 46),Z2583,Z2583⟩,Z3613⟩,⟨⟨Z887,(R (R Z4972 u15 15) u79 79),Z887,Z887⟩,⟨(R u53 Z1885 53),Z5966,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4119 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1157 87),(R Z5152 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2158 u46 46),(R Z6796 u30 30),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R u124 (R (R Z3103 u116 116) u123 123) 124) u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z4477 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1391 u123 123),(R Z5464 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2428,(R (R Z7157 u64 64) u128 128),Z2428,Z2428⟩,Z3424⟩,⟨⟨(R u78 Z632 78),Z4704,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,(R Z5692 u102 102),Z1729,Z1729⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7511 u64 64) u128 128),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3677⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1948 u46 46),(R Z6094 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2835 117),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4174,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1193 32),(R Z5332 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2222,(R (R Z6900 u64 64) u128 128),Z2222,Z2222⟩,Z3202⟩,⟨⟨(R u65 Z418 65),(R Z4508 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z5525 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z7248 u30 30),Z2454,Z2454⟩,Z3485⟩,⟨⟨(R u78 Z693 78),(R (R Z4919 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1797,(R Z5760 u106 106),Z1797,Z1797⟩,⟨(R u53 Z2727 53),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3725⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2024,Z6350,Z2024,Z2024⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z7806 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩,(R Z3926 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5043 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2073,Z6606,Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4297 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),(R Z5390 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2267 u60 60),(R (R Z7015 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3323⟩,⟨⟨(R Z541 u79 79),Z4600,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1560 32),Z5566,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2506 u128 128),(R (R Z7382 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R (R Z4958 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z5839,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4103 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,Z5107,Z1113,Z1113⟩,⟨(R u121 Z2123 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z334,(R Z4376 u102 102),Z334,Z334⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨Z2334,(R Z7078 u46 46),Z2334,Z2334⟩,Z3380⟩,⟨⟨(R u68 Z580 68),Z4676,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R (R Z5667 u102 102) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R Z7464 u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3620⟩,⟨⟨(R Z911 u90 90),(R (R Z4977 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1911 117),(R Z5990 u30 30),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R Z7742 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4134,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1163 87),Z5165,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2189,(R (R Z6846 u30 30) u116 116),Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z372 68),(R Z4487 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,Z5479,Z1396,Z1396⟩,⟨Z2433,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4905 u15 15) u79 79) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1738,(R Z5698 u102 102),Z1738,Z1738⟩,⟨Z2667,(R Z7525 u30 30),Z2667,Z2667⟩,Z3690⟩,⟨⟨(R u87 Z954 87),(R (R Z5006 u15 15) u79 79),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1998 u47 47),(R (R Z6166 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7786 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4187,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z5353 u90 90) u102 102) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2233,(R Z6913 u46 46),Z2233,Z2233⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z427 65),Z4517,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z5534,Z1475,Z1475⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7273,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u78 Z697 78),(R (R (R (R Z4940 u15 15) u79 79) u90 90) u102 102),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1808,(R Z5785 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩,⟨⟨(R u68 Z1004 68),(R (R Z5024 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2028,(R Z6394 u116 116),Z2028,Z2028⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7812 u46 46) u47 47),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩,(R (R Z4052 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4089 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5049 u15 15) u79 79),Z1079,Z1079⟩,⟨(R Z2079 u102 102),(R Z6666 u116 116),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2943 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R Z4306 u90 90),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5396 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2278 124),(R (R Z7030 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3341⟩,⟨⟨(R u4 Z548 4),Z4628,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 Z1594 87),Z5573,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R (R Z4962 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z5846,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R (R Z7683 u46 46) u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4107 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5130 u102 102),Z1118,Z1118⟩,⟨(R Z2131 u106 106),Z6749,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z341 4),Z4397,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1367,(R Z5443 u102 102),Z1367,Z1367⟩,⟨Z2345,(R (R Z7094 u64 64) u128 128),Z2345,Z2345⟩,Z3386⟩,⟨⟨(R u68 Z589 68),Z4687,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1698 65),(R Z5681 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2622,(R Z7475 u46 46),Z2622,Z2622⟩,Z3641⟩,⟨⟨(R Z916 u90 90),(R (R (R Z4993 u15 15) u79 79) u102 102),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z6026 u64 64) u128 128),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2807 53),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4148,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1172 87),Z5171,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2209,(R (R Z6862 u64 64) u128 128),Z2209,Z2209⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z379 68),(R Z4491 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1418 u60 60),Z5486,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2441,Z7191,Z2441,Z2441⟩,Z3447⟩,⟨⟨(R u78 Z685 78),(R (R Z4910 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5725,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),(R (R Z7545 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3707⟩,⟨⟨(R u4 Z973 4),(R (R Z5011 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2008,Z6246,Z2008,Z2008⟩,⟨Z2859,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2859,Z2859⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4267 u90 90) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1212 87),(R (R Z5358 u90 90) u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2240 u123 123),Z6934,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z436,Z4536,Z436,Z436⟩,⟨Z1495,(R Z5542 u106 106),Z1495,Z1495⟩,⟨Z2485,(R (R Z7282 u64 64) u128 128),Z2485,Z2485⟩,Z3521⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1816,Z5809,Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩,⟨⟨Z1023,(R (R Z5029 u15 15) u79 79),Z1023,Z1023⟩,⟨Z2033,(R Z6442 u116 116),Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4061 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4068 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z5035 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2047,(R Z6546 u30 30),Z2047,Z2047⟩,⟨(R u57 Z2926 57),(R (R Z7828 u46 46) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4284 u90 90),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1234 u96 96),(R Z5371 u90 90),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2247,Z6964,Z2247,Z2247⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z462 u14 14),(R Z4567 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1535,Z5551,Z1535,Z1535⟩,⟨Z2495,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2495,Z2495⟩,Z3533⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1827 4),Z5824,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R (R Z5076 u90 90) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z6702 u47 47) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z262 78),Z4328,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1309 u30 30),(R Z5406 u90 90),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7038,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3357⟩,⟨⟨(R u4 Z560 4),Z4645,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1614 32),(R Z5655 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,Z7427,Z2576,Z2576⟩,Z3594⟩,⟨⟨Z877,(R (R (R Z4969 u15 15) u79 79) u106 106),Z877,Z877⟩,⟨(R u53 Z1874 53),Z5862,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z7708 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4116 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,Z5141,Z1125,Z1125⟩,⟨Z2152,Z6787,Z2152,Z2152⟩,(R (R u124 (R (R Z3100 u116 116) u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z352 4),Z4420,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1384,(R Z5454 u106 106),Z1384,Z1384⟩,⟨(R u78 Z2384 78),(R (R Z7144 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3417⟩,⟨⟨Z619,Z4694,Z619,Z619⟩,⟨Z1720,(R Z5688 u102 102),Z1720,Z1720⟩,⟨Z2639,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2639,Z2639⟩,Z3671⟩,⟨⟨(R Z938 u23 23),(R (R (R Z4998 u15 15) u79 79) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4165,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1180 87),Z5192,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2217,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2217,Z2217⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4498 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5521 u102 102),Z1461,Z1461⟩,⟨(R Z2451 u79 79),Z7220,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3475⟩,⟨⟨(R u78 Z690 78),(R (R Z4915 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1788,Z5745,Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R (R Z7561 u46 46) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2018,Z6326,Z2018,Z2018⟩,⟨(R Z2883 u64 64),(R (R Z7802 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z5040 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2056,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2056,Z2056⟩,⟨(R u121 Z2931 121),(R Z7835 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4292 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1245 57),(R (R Z5381 u90 90) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2264,(R (R Z6991 u64 64) u128 128),Z2264,Z2264⟩,Z3317⟩,⟨⟨(R Z515 u15 15),(R Z4587 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,Z5562,Z1553,Z1553⟩,⟨(R Z2503 u128 128),(R (R (R Z7361 u30 30) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3550⟩,⟨⟨(R u78 Z799 78),(R (R Z4955 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),Z5834,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4100 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,Z5098,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6716,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z4354,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1341,(R Z5419 u102 102),Z1341,Z1341⟩,⟨Z2323,Z7070,Z2323,Z2323⟩,Z3375⟩,⟨⟨(R u4 Z566 4),Z4668,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5663 u102 102) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,(R (R Z7433 u64 64) u128 128),Z2585,Z2585⟩,Z3614⟩,⟨⟨Z888,(R (R Z4973 u15 15) u79 79),Z888,Z888⟩,⟨(R u53 Z1887 53),Z5970,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2781 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4120 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5153 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2159 u46 46),Z6823,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z366 68),(R Z4481 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1393 u123 123),(R Z5465 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2429,(R (R Z7162 u64 64) u128 128),Z2429,Z2429⟩,Z3425⟩,⟨⟨(R u78 Z634 78),Z4708,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1734,(R Z5693 u102 102),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z7514,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3679⟩,⟨⟨(R Z943 u23 23),(R (R Z5003 u15 15) u79 79),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1949 u46 46),(R (R Z6098 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R (R (R Z7768 u30 30) u64 64) u116 116) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4182,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),(R Z5333 u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,Z3204⟩,⟨⟨(R u65 Z421 65),(R Z4509 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5526 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2472,(R (R Z7253 u30 30) u46 46),Z2472,Z2472⟩,Z3488⟩,⟨⟨(R u78 Z694 78),(R (R Z4920 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1799,(R Z5767 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2728 53),(R Z7574 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩,⟨⟨(R u4 Z990 4),(R (R Z5021 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2025,Z6370,Z2025,Z2025⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5045 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,(R Z6622 u116 116),Z2076,Z2076⟩,⟨(R u121 Z2939 121),(R (R (R Z7842 u64 64) u116 116) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4298 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1274 121),(R Z5391 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2268 u60 60),(R (R Z7021 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3331⟩,⟨⟨Z543,Z4616,Z543,Z543⟩,⟨Z1566,Z5568,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7384 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3570⟩,⟨⟨(R u1 Z823 1),(R (R Z4959 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1848 68),Z5841,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z7674 u46 46),Z2753,Z2753⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4104 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6733,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),Z4380,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1362,Z5423,Z1362,Z1362⟩,⟨Z2336,(R (R Z7081 u64 64) u128 128),Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u68 Z581 68),Z4677,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R (R Z5668 u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R (R Z7467 u64 64) u128 128),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3633⟩,⟨⟨Z913,(R (R Z4978 u15 15) u79 79),Z913,Z913⟩,⟨(R u117 Z1913 117),Z6002,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),(R (R Z7744 u30 30) u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4141 u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1164 87),Z5167,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2193,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2193,Z2193⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z373 68),(R Z4488 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),Z5481,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2435,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u78 Z681 78),(R (R Z4906 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5701 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2672,(R (R Z7527 u30 30) u46 46),Z2672,Z2672⟩,Z3691⟩,⟨⟨(R u87 Z961 87),(R (R Z5007 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2001 u47 47),Z6206,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2846 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4188,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1205 u23 23),(R (R Z5355 u90 90) u102 102),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2236 u123 123),(R (R Z6916 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z428 65),Z4528,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z5535,Z1476,Z1476⟩,⟨Z2481,(R Z7274 u46 46),Z2481,Z2481⟩,Z3501⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4941 u15 15) u79 79) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1813,(R Z5788 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R Z7592 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩,⟨⟨(R u68 Z1008 68),(R (R Z5025 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2029,(R (R Z6398 u64 64) u128 128),Z2029,Z2029⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z7813 u46 46) u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩,(R (R (R Z4057 u15 15) u79 79) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4090 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5050 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z2080 u102 102),(R (R Z6669 u64 64) u128 128),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2944 121),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4307 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5397 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2285 124),(R (R Z7031 u46 46) u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3351⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1597 87),Z5575,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩,⟨⟨(R u65 Z851 65),(R (R Z4964 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z5852,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z4108 u15 15) u79 79),Z88,Z88⟩,⟨Z1119,(R Z5131 u102 102),Z1119,Z1119⟩,⟨Z2140,(R (R Z6763 u64 64) u128 128),Z2140,Z2140⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z345 4),Z4398,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1368,(R (R Z5444 u102 102) u106 106),Z1368,Z1368⟩,⟨Z2346,(R Z7097 u30 30),Z2346,Z2346⟩,Z3390⟩,⟨⟨(R u68 Z590 68),Z4688,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),(R Z5683 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z7478 u64 64) u128 128),Z2623,Z2623⟩,Z3642⟩,⟨⟨Z917,(R (R (R Z4994 u15 15) u79 79) u102 102),Z917,Z917⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u53 Z2808 53),(R (R Z7755 u30 30) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4149 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1176 87),Z5173,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2210 u47 47),Z6864,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3158⟩,⟨⟨Z384,(R Z4492 u102 102),Z384,Z384⟩,⟨(R u124 Z1429 124),Z5487,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2444,Z7197,Z2444,Z2444⟩,Z3469⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z7547,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3710⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,(R (R Z6290 u64 64) u128 128),Z2010,Z2010⟩,⟨Z2865,(R (R (R Z7796 u64 64) u116 116) u128 128),Z2865,Z2865⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4268 u90 90) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1215 87),(R (R Z5359 u90 90) u102 102),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2241 u123 123),Z6940,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R Z3233 u64 64)⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨Z1497,(R Z5543 u106 106),Z1497,Z1497⟩,⟨Z2487,(R (R Z7286 u64 64) u128 128),Z2487,Z2487⟩,Z3527⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1817,Z5817,Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩,⟨⟨(R u53 Z1030 53),(R (R Z5030 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2038,(R (R Z6489 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u57 Z2918 57),(R Z7821 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4062 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26442 ok26442)
