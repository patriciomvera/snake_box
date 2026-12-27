import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s14918 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1153040264614051902) (lf 155659) (lf 155659)) (lf 97318457409704) (lf 8389500973) (lf 1022431474018287628)) (node (lf 9731956877) (lf 4228325425) (lf 17249059068) (lf 1044959919260631078)) (node (lf 2214764557) (lf 12249124496039062568972) (lf 3318163) (lf 7231844330904412749838)) (node (lf 11879653541) (lf 119311374549144) (lf 113261375242286) (lf 8560118000500578123808))) (node (node (lf 1384593) (lf 103915996881045) (lf 16040714415) (lf 1022407285298987028)) (node (lf 10403111059) (lf 6778626117) (lf 3162391) (lf 17181925564)) (node (lf 104464343318670) (lf 131405666967695) (lf 3506547) (lf 6789077440436839301140)) (node (lf 12550758563) (lf 2105553) (lf 125356405981236) (lf 1153022670682914852))) (node (node (lf 13624369291) (lf 1414164371814629402) (lf 16980549813) (lf 124804636852246)) (node (lf 118207768879251) (lf 117661570228418) (lf 3457327) (lf 140753059471464)) (node (lf 99517145063587) (lf 14027448465) (lf 3408255) (lf 1153025968144105492)) (node (lf 103915460010125) (lf 7047012391) (lf 1867876) (lf 1044938479454978096))) (node (node (lf 13892722831) (lf 139100906021045) (lf 17249050869) (lf 1022424878290599968)) (node (lf 12416393367) (lf 15638012101) (lf 3457357) (lf 846777894411108364)) (node (lf 11678310562) (lf 135804250415303) (lf 9298122878036193493036) (lf 1153022670011826202)) (node (lf 131404458762415) (lf 1630363545496010794) (lf 8412679181188222074958) (lf 1153035866164822072)))) (node (node (node (node (lf 548899) (lf 1153035867104346182) (lf 548899) (lf 548899)) (lf 1466419) (lf 15906676909) (lf 140752723214348)) (node (lf 10805715085) (lf 175926021652528) (lf 3383707) (lf 1044959919931719728)) (node (lf 10805797015) (lf 14027432077) (lf 3457381) (lf 7674638246268285353998)) (node (lf 15637815465) (lf 23220273178) (lf 125356003328046) (lf 936852087324147744))) (node (node (lf 1646761) (lf 9002839869819446395028) (lf 2007251) (lf 1022424877485293588)) (node (lf 14161240211) (lf 1026932878649893058) (lf 3293463) (lf 1022431477910601798)) (node (lf 1319065) (lf 936862535504150670) (lf 3449251) (lf 846764700808249364)) (node (lf 11068532859376786292772) (lf 17248755873) (lf 1523770) (lf 1153018272770555942))) (node (node (lf 9887797121270329483274) (lf 105016045559979) (lf 7047159865) (lf 124807187480602)) (node (lf 1253401) (lf 5436416069) (lf 3440955) (lf 846758103201513484)) (node (lf 125906229469349) (lf 14430134419) (lf 3539327) (lf 1153009475603660822)) (node (lf 8707709976289488486540) (lf 860261) (lf 112162668904506) (lf 1153030368069730352))) (node (node (lf 927837190414786698) (lf 138551150198964) (lf 16980484285) (lf 124805307940896)) (node (lf 14563877013) (lf 630859) (lf 3260753) (lf 936852085981970444)) (node (lf 3825541159) (lf 135804116066455) (lf 98967723868206) (lf 140750106083354)) (node (lf 131404458745999) (lf 1941675) (lf 125358687682646) (lf 972881985733853246)))) (node (node (node (node (lf 1335443) (lf 972891875030270032) (lf 1335443) (lf 1335443)) (lf 12550824099) (lf 1957999) (lf 1022408384407977998)) (node (lf 14027202705) (lf 1597507) (lf 3260681) (lf 1044959920468590648)) (node (lf 12819112087) (lf 1695823) (lf 3457383) (lf 140750105985038)) (node (lf 3959808043) (lf 6376054863) (lf 112162266251316) (lf 140750106132512))) (node (node (lf 1812045835) (lf 3825639449) (lf 2023635) (lf 124804502634516)) (node (lf 98966248267922) (lf 12027664488512367419458) (lf 3522845) (lf 1022435876628267088)) (node (lf 12013838499) (lf 1071970524325265550) (lf 3391869) (lf 846777894947979284)) (node (lf 97318390292621) (lf 1859747) (lf 139651667968076) (lf 1153025969352065062))) (node (node (lf 112159850864778) (lf 103916399583387) (lf 2072827) (lf 124804905287706)) (node (lf 5972893719) (lf 7047094345) (lf 3375425) (lf 1153006176397639692)) (node (lf 1026919682362613922) (lf 22817570836) (lf 125355869110316) (lf 1153035863883120662)) (node (lf 26941189316623) (lf 15638233256) (lf 9298122885732774887482) (lf 1153049059767681072))) (node (node (lf 3288473615) (lf 4228341807) (lf 210015244632126) (lf 1022413883442593828)) (node (lf 221203) (lf 13758980235) (lf 3490133) (lf 140750105968652)) (node (lf 7046766629) (lf 9076770979996205891734) (lf 117659421818926) (lf 1153012774809681952)) (node (lf 8781505959783715651726) (lf 1859787) (lf 139653278580836) (lf 140750643232836)))) (node (node (node (node (lf 335889) (lf 1153049062452035672) (lf 335889) (lf 335889)) (lf 1387139475112869908) (lf 8523735087) (lf 1022435872199081998)) (node (lf 10134659219) (lf 13624729795) (lf 3244301) (lf 124808529936464)) (node (lf 12819062927) (lf 52232104501263) (lf 3285391) (lf 1153035863346249742)) (node (lf 11611234443) (lf 1576329145188270158) (lf 138550545711156) (lf 8560226086891635212320))) (node (node (lf 11476770955) (lf 12416614552) (lf 1859763) (lf 1022418280549646358)) (node (lf 12080840853) (lf 963883583378350274) (lf 3227943) (lf 124809066037336)) (node (lf 10773132750418941878306) (lf 1513254010252492816) (lf 3506557) (lf 972880883537870868)) (node (lf 130304007577765) (lf 128108474179749) (lf 139651802185806) (lf 8560118009296671146032))) (node (node (lf 1215997189231337482) (lf 9224227824150619963546) (lf 25502392428) (lf 1022408385615937568)) (node (lf 3825475609) (lf 14564270279) (lf 3227975) (lf 1153009474932572172)) (node (lf 96218610196643) (lf 48934106488855) (lf 112161729380396) (lf 1153009475872096282)) (node (lf 97318524510351) (lf 893003) (lf 9371873843126332932172) (lf 1044938479991849016))) (node (node (lf 5435957261) (lf 140200551866543) (lf 1153061709118619838) (lf 140752723410980)) (node (lf 102264984453258) (lf 1679437) (lf 3473755) (lf 5903624714399380570126)) (node (lf 11342766245) (lf 729175) (lf 102266258800686) (lf 8560081971703559094304)) (node (lf 3288719405) (lf 9224444023323630321834) (lf 1022413881831981068) (lf 140751985410136))))) (node (node (node (node (node (lf 286731) (lf 140750239809598) (lf 286731) (lf 286731)) (lf 97318457409680) (lf 7315497005) (lf 1022435872064864268)) (node (lf 10805715087) (lf 4228325409) (lf 3416479) (lf 1022418282294476848)) (node (lf 156132798840852) (lf 114912724082829) (lf 3342687) (lf 7674566188674247294990)) (node (lf 12416524453) (lf 23220437066) (lf 8412679163596036030510) (lf 1153022670414479392))) (node (node (lf 1646737) (lf 6936804533563976614036) (lf 3031090) (lf 1022408384810631188)) (node (lf 12013723795) (lf 11953940561512800755778) (lf 3211543) (lf 1022431477776384068)) (node (lf 104464343285902) (lf 113813078204559) (lf 3252619) (lf 846761402273316884)) (node (lf 12550758539) (lf 1712289) (lf 139650057355316) (lf 140750106165284))) (node (node (lf 7453250302387237781643) (lf 1414164371814563866) (lf 16443547829) (lf 1044959918186889238)) (node (lf 14429659287) (lf 1646665) (lf 3309873) (lf 5903597691702104670220)) (node (lf 99517413499043) (lf 14027432137) (lf 3441023) (lf 1153035863748902932)) (node (lf 130304812884109) (lf 196819964198982) (lf 2064508) (lf 140750106263600))) (node (node (lf 13892706443) (lf 139100906021037) (lf 17249050861) (lf 1022425977802244128)) (node (lf 14563877015) (lf 15638077641) (lf 3490125) (lf 7674674273965792755724)) (node (lf 1384489) (lf 119311441649815) (lf 125355869110316) (lf 936852086921494554)) (node (lf 131403519221903) (lf 1958125) (lf 117661569302606) (lf 1153040264211398712)))) (node (node (node (node (lf 1204363) (lf 972886377472131142) (lf 1204363) (lf 1204363)) (lf 3959857203) (lf 16980484301) (lf 1022398488803180558)) (node (lf 11879456909) (lf 175926021652512) (lf 3178761) (lf 140752723509296)) (node (lf 10805797007) (lf 13758931085) (lf 3506533) (lf 1153018271159943182)) (node (lf 15637881001) (lf 190221820444698) (lf 138550143057966) (lf 972880884343177248))) (node (node (lf 109962438312080) (lf 9002857884217955877012) (lf 2007219) (lf 1022425976996937748)) (node (lf 7748434236364146507923) (lf 125357748953282) (lf 3326231) (lf 1022435875957178438)) (node (lf 1319057) (lf 8781587041621250719886) (lf 3187075) (lf 1153009475469443092)) (node (lf 11068532859376786292748) (lf 140751985574048) (lf 139650460008506) (lf 8560118003799113007142))) (node (node (lf 112711552835723) (lf 105016045559963) (lf 25233784920) (lf 1022425977399590938)) (node (lf 1677910037) (lf 5973286981) (lf 3506491) (lf 1153002877862707212)) (node (lf 125906229502117) (lf 5973254165) (lf 95669054717996) (lf 1153018271696814102)) (node (lf 8707709974640019669132) (lf 7047258153) (lf 9298077849736501100602) (lf 1153035865627951152))) (node (node (lf 1187857) (lf 138551150198956) (lf 9445872513900345131196) (lf 1044959918857977888)) (node (lf 12416458905) (lf 647243) (lf 3342673) (lf 972880883000999948)) (node (lf 7046766631) (lf 1108004270019068102) (lf 98967723868206) (lf 1153025968546758682)) (node (lf 7010555477762724118670) (lf 1958115) (lf 138552827412566) (lf 140750240579646)))) (node (node (node (node (lf 1597587) (lf 140751447769168) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 1040495) (lf 1022413881966198798)) (node (lf 1204243) (lf 4765294659) (lf 3293449) (lf 140752723574840)) (node (lf 12819112079) (lf 52232238784583) (lf 3359083) (lf 1153025967741452302)) (node (lf 11745468587) (lf 8523604055) (lf 113261777895476) (lf 1153025968949411872))) (node (node (lf 1812062219) (lf 466997) (lf 2023603) (lf 1044959918052671508)) (node (lf 10201768082) (lf 113812943986883) (lf 3195173) (lf 124808529166416)) (node (lf 12013854883) (lf 1712209) (lf 3416479) (lf 1153022669609173012)) (node (lf 103915460059277) (lf 57731139018789) (lf 117661569302606) (lf 1153035864956862502))) (node (node (lf 112161729912970) (lf 105015911211163) (lf 2089211) (lf 1044959918455324698)) (node (lf 2214797333) (lf 7047159881) (lf 3522881) (lf 6493974566855176880140)) (node (lf 1026919682631049378) (lf 1761367) (lf 1409068) (lf 140747555454998)) (node (lf 34637904994319) (lf 128108407095464) (lf 125356808634426) (lf 936852088934760504))) (node (node (lf 5435957263) (lf 8523341883) (lf 210015244501054) (lf 1022418281489170468)) (node (lf 483355) (lf 13893198019) (lf 3359067) (lf 1153025967607234572)) (node (lf 3825606697) (lf 1108004270018969750) (lf 1425454) (lf 6789194540624220913696)) (node (lf 8781505959783715618958) (lf 1859755) (lf 1022395190134030348) (lf 140750777450566)))) (node (node (node (node (lf 598057) (lf 140753058463838) (lf 598057) (lf 598057)) (lf 103916265447589) (lf 7449731119) (lf 1044959917650018318)) (node (lf 10403094675) (lf 14161600707) (lf 3162383) (lf 124809066807384)) (node (lf 12819030159) (lf 114912858300559) (lf 3482023) (lf 972855591146553358)) (node (lf 11745452195) (lf 1777873) (lf 139650057355316) (lf 1153035864554209312))) (node (node (lf 13624254603) (lf 12416516248) (lf 1728691) (lf 1022425977131155478)) (node (lf 1237015) (lf 113263121064130) (lf 3260711) (lf 1044959922616074328)) (node (lf 10773348923201055662114) (lf 1513254010118275088) (lf 3539325) (lf 103364025892884)) (node (lf 103915728511117) (lf 9003074085041039229124) (lf 1753174) (lf 1153022671488221232))) (node (node (lf 1216014781417381898) (lf 9224218816401005428890) (lf 25502392428) (lf 1022413883174158368)) (node (lf 5972959257) (lf 15638012103) (lf 3260743) (lf 846773496364531724)) (node (lf 95668787273890) (lf 52232641372183) (lf 113261241024556) (lf 846773497304055834)) (node (lf 97318524477583) (lf 909387) (lf 9298122895628379537484) (lf 140750106329144))) (node (node (lf 3288604689) (lf 17114325179) (lf 1153061709118554302) (lf 1022413883576811558)) (node (lf 2214813717) (lf 44535388872717) (lf 3490139) (lf 1153003977508569102)) (node (lf 11879653543) (lf 729161) (lf 9297996778346138517550) (lf 1153018272367902752)) (node (lf 11215841098488869093392) (lf 8389501029) (lf 1022418279878557708) (lf 17181409374))))) (node (node (node (node (node (lf 548875) (lf 8560262135479863541828) (lf 548875) (lf 548875)) (lf 97318457376912) (lf 16980484325) (lf 124803965763596)) (node (lf 11879456911) (lf 4228259873) (lf 3514795) (lf 124807187660848)) (node (lf 156132798840844) (lf 13758980237) (lf 3514795) (lf 1153009475066789902)) (node (lf 15637749925) (lf 23220437018) (lf 117659421818926) (lf 855787294031331360))) (node (node (lf 1384601) (lf 9002857885867424759972) (lf 2023669) (lf 1022418280415428628)) (node (lf 14161207443) (lf 125907840311491) (lf 3227927) (lf 1044959921273897028)) (node (lf 104463940632718) (lf 131405532684431) (lf 3408249) (lf 1153006176934510612)) (node (lf 1417261) (lf 2105505) (lf 117660227125306) (lf 6789194543922755797030))) (node (node (lf 1155085) (lf 1414162721943142426) (lf 17114783959) (lf 1022405086678351898)) (node (lf 14429642899) (lf 5436416071) (lf 3424565) (lf 6493893502061884063756)) (node (lf 125906229436579) (lf 941365585509941392) (lf 3473791) (lf 140747421237268)) (node (lf 8707709976289488486564) (lf 196819963920422) (lf 2080894) (lf 1153025970023153712))) (node (node (lf 113811198697611) (lf 139100905971885) (lf 17249050813) (lf 1022431475360464928)) (node (lf 10805780629) (lf 15638143177) (lf 3178833) (lf 1153022669072302092)) (node (lf 2751782949) (lf 135804250415255) (lf 138550008840236) (lf 972880883940524058)) (node (lf 105015105904783) (lf 1941731) (lf 9298122896727891165262) (lf 140749837156408)))) (node (node (node (node (lf 1335435) (lf 140750776680518) (lf 1335435) (lf 1335435)) (lf 12550840499) (lf 16980484269) (lf 1022401787338113038)) (node (lf 14026940557) (lf 175926021586976) (lf 3211529) (lf 140754334122032)) (node (lf 12819112091) (lf 15906480269) (lf 3359079) (lf 846777894545326094)) (node (lf 3154485291) (lf 2072781) (lf 139649654702126) (lf 103364831199264))) (node (node (lf 1138699) (lf 9002857885867424645268) (lf 2056439) (lf 1022431474555158548)) (node (lf 1220629) (lf 125358017388738) (lf 3375389) (lf 124807858077766)) (node (lf 2617548835) (lf 1071971074416656526) (lf 3219847) (lf 846773496901402644)) (node (lf 97318390292645) (lf 1876195) (lf 1671244) (lf 1153022670817132582))) (node (node (lf 112711552868493) (lf 103916399648939) (lf 25233784888) (lf 1022431474957811738)) (node (lf 2214797335) (lf 7047028805) (lf 3522875) (lf 846759202713157644)) (node (lf 810742502202319010) (lf 22817734724) (lf 95669054717996) (lf 1153022669743390742)) (node (lf 1433647) (lf 860201) (lf 113262180548666) (lf 1153040263674527792))) (node (node (lf 1140973581) (lf 138551150149804) (lf 2089087) (lf 140752723378208)) (node (lf 14564139161) (lf 13893214411) (lf 3375445) (lf 103363489021964)) (node (lf 3288670245) (lf 972895731106496662) (lf 102266258800686) (lf 1153035864151556122)) (node (lf 8781505959783715651750) (lf 1958091) (lf 139652339056726) (lf 972885284268736580)))) (node (node (node (node (lf 1597603) (lf 1153049061915164752) (lf 1597603) (lf 1597603)) (lf 1482805) (lf 909359) (lf 1022425976594284558)) (node (lf 1543675923) (lf 13356277955) (lf 3326217) (lf 124807724630084)) (node (lf 10403111055) (lf 44535523106831) (lf 3391851) (lf 7969885230639977381902)) (node (lf 11611234467) (lf 8523604047) (lf 117659824472116) (lf 7674728328156437577760))) (node (node (lf 9597722763) (lf 466969) (lf 2056419) (lf 140752723279892)) (node (lf 98966248267922) (lf 118211393167559) (lf 3227941) (lf 1044959922079203408)) (node (lf 8338730055520019054755) (lf 12396576851988690042896) (lf 3441021) (lf 855787293226024980)) (node (lf 103915728511141) (lf 1603340847951945796) (lf 1687630) (lf 140748629196838))) (node (node (lf 112161729937549) (lf 9224227824150620029098) (lf 2056379) (lf 140752723329050)) (node (lf 3825410069) (lf 13490512069) (lf 3547567) (lf 846764700271378444)) (node (lf 1368103) (lf 52232775721031) (lf 139649520484396) (lf 1153049058022850582)) (node (lf 34637770711055) (lf 15638003880) (lf 139650460008506) (lf 972880885953790008))) (node (node (lf 2214731789) (lf 8523341871) (lf 1720444884026638398) (lf 124807187562532)) (node (lf 12550627475) (lf 13893197963) (lf 3391835) (lf 1153035863212032012)) (node (lf 7046832169) (lf 1108003719927611542) (lf 138550143057966) (lf 846773497706709024)) (node (lf 8781505959233624260750) (lf 2056395) (lf 1022405085738827788) (lf 140751448539216)))) (node (node (node (lf 1188989886728962064) (lf 103916265447573) (lf 17114718415) (lf 1022399588717477908)) (node (lf 12013707411) (lf 8338874188302428700867) (lf 3244303) (lf 127558584074344)) (node (lf 87971266216078) (lf 131405666967751) (lf 3391859) (lf 140747018584078)) (node (lf 12550791339) (lf 2105561) (lf 9371864822732938641460) (lf 140748226543648))) (node (node (lf 10403045515) (lf 101716906541208) (lf 9224480056518695862450) (lf 1022431474689376278)) (node (lf 152833727062034) (lf 117661167575234) (lf 3375405) (lf 140752723837016)) (node (lf 10773348927599370633253) (lf 14027448525) (lf 3359103) (lf 1044938477575929876)) (node (lf 130304812916909) (lf 9003074085041039229092) (lf 138552827412566) (lf 936852088397889584))) (node (node (lf 1216014783430656015) (lf 9224227823600260169882) (lf 3113085) (lf 1022418281220735008)) (node (lf 5973155865) (lf 14027399365) (lf 3342663) (lf 7674638245168773726220)) (node (lf 11275657378) (lf 119311441748167) (lf 9371873825534146887724) (lf 1153018271965249562)) (node (lf 131403519221927) (lf 909355) (lf 125358016593996) (lf 1153025970560024632))) (node (node (lf 5436088337) (lf 17114325167) (lf 1148555360443678910) (lf 1022418281623388198)) (node (lf 2214813709) (lf 12249124497688531386436) (lf 3539291) (lf 1153006176531857422)) (node (lf 12416524455) (lf 14564384969) (lf 7896125293534955274286) (lf 846777895753285664)) (node (lf 97318524526761) (lf 7315693645) (lf 124807187365900) (lf 140753059151976))))) (node (node (node (node (node (lf 286739) (lf 140750642462788) (lf 286739) (lf 286739)) (lf 97318323159184) (lf 15906676941) (lf 1044959917515800588)) (node (lf 14026940559) (lf 3825606689) (lf 3547567) (lf 1022431476434206768)) (node (lf 156132396138508) (lf 14027432133) (lf 3375461) (lf 1153012773601722382)) (node (lf 12416589993) (lf 190221820444698) (lf 9298122879135705120814) (lf 882808891795603488))) (node (node (lf 1646745) (lf 9002857885867424759956) (lf 2007267) (lf 124807187431444)) (node (lf 12013756563) (lf 112163609419970) (lf 3277079) (lf 140752723673156)) (node (lf 1318945) (lf 1071971074416656582) (lf 3424633) (lf 6789122476433113088020)) (node (lf 26941055082509) (lf 14564335777) (lf 125356808634426) (lf 8560081975002093977638))) (node (node (lf 5167751181) (lf 105016045559987) (lf 17047675094) (lf 1022418280818081818)) (node (lf 117657945956498) (lf 7047028807) (lf 3359035) (lf 7674485122781442850828)) (node (lf 99517413531813) (lf 14430134467) (lf 3506559) (lf 6789122477532624715798)) (node (lf 8707655931444491223180) (lf 1908841) (lf 139654889193596) (lf 1153029268558086192))) (node (node (lf 13892968591) (lf 103916332548268) (lf 16980549821) (lf 1022435873407041568)) (node (lf 12416393365) (lf 1663051) (lf 3244369) (lf 855787292689154060)) (node (lf 3288670247) (lf 118211661586583) (lf 139649520484396) (lf 103364428546074)) (node (lf 131404458746023) (lf 1941707) (lf 125358150811726) (lf 1153049060304551992)))) (node (node (node (node (lf 1597579) (lf 1153049061244076102) (lf 1597579) (lf 1597579)) (lf 12148170915) (lf 15906480301) (lf 1022405085873045518)) (node (lf 11879587985) (lf 175925618933792) (lf 3227913) (lf 124807187726392)) (node (lf 10805764239) (lf 8707800064226900869260) (lf 3424615) (lf 1153022669206519822)) (node (lf 3959791659) (lf 2064588) (lf 102266661453876) (lf 1044938478381236256))) (node (node (lf 1006739467) (lf 1515577) (lf 2023651) (lf 1022435872601735188)) (node (lf 434197) (lf 1630279) (lf 3490077) (lf 140752723689542)) (node (lf 11208532131) (lf 1071971074416623758) (lf 3375485) (lf 1153018271562596372)) (node (lf 103915728511147) (lf 1859779) (lf 138552156323916) (lf 140750106181670))) (node (node (lf 94567664820362) (lf 103916399648923) (lf 25233653816) (lf 1022435873004388378)) (node (lf 3825410071) (lf 5973352521) (lf 3350935) (lf 846761401736445964)) (node (lf 1026915284316102818) (lf 22817734676) (lf 98967589650476) (lf 140750106050582)) (node (lf 34637904994343) (lf 15638233288) (lf 9298086856935755857978) (lf 140749300285488))) (node (node (lf 2214731791) (lf 1564735) (lf 210015244632158) (lf 1022408385884373028)) (node (lf 1269787) (lf 13758980291) (lf 3424597) (lf 1044938477039058956)) (node (lf 3825541157) (lf 1108004270019068054) (lf 112161863598126) (lf 140747823890458)) (node (lf 8781442908838841073806) (lf 1958059) (lf 138553766936676) (lf 107764756758596)))) (node (node (node (node (lf 106663500726410) (lf 140751984640088) (lf 106663500726410) (lf 106663500726410)) (lf 31339638464533) (lf 8523735119) (lf 1022431474152505358)) (node (lf 1812127763) (lf 13624713411) (lf 3195149) (lf 124807858847814)) (node (lf 12819062935) (lf 52232238784527) (lf 3457387) (lf 1153030365788028942)) (node (lf 12550774955) (lf 69825364418639) (lf 1474612) (lf 8560172043696106668064))) (node (node (lf 10403029131) (lf 12416614568) (lf 1859795) (lf 1022405086409916438)) (node (lf 12080816274) (lf 118211393151171) (lf 3309861) (lf 140752723771472)) (node (lf 1351717) (lf 12396576851988690042896) (lf 3473789) (lf 936852086518841364)) (node (lf 97318390243469) (lf 1603340847750348836) (lf 138552290541646) (lf 846777896827027504))) (node (node (lf 1171471) (lf 9224227824150620029082) (lf 2072701) (lf 1022407286104293408)) (node (lf 5972893717) (lf 14027399367) (lf 3195205) (lf 7674566187574735667212)) (node (lf 1324083581899038754) (lf 52232775720983) (lf 102266124582956) (lf 846764701210902554)) (node (lf 91277957943850287122169870) (lf 909421) (lf 113263388508236) (lf 103366441812024))) (node (node (lf 3288473613) (lf 12819325103) (lf 1153061709118619886) (lf 1044959919126413348)) (node (lf 12550627467) (lf 927853687049044106) (lf 3440987) (lf 140746884366348)) (node (lf 7046897705) (lf 1777753) (lf 139649654702126) (lf 7674638256163890004000)) (node (lf 1450033) (lf 1663147) (lf 1022408384273760268) (lf 118759873036376)))) (node (node (node (lf 1253521) (lf 101716973625493) (lf 17114718383) (lf 1022405086275698708)) (node (lf 14161191059) (lf 1613893) (lf 3260687) (lf 17181728956)) (node (lf 104464343318678) (lf 114912858267791) (lf 3424627) (lf 5903633724897170210836)) (node (lf 11745452171) (lf 1777825) (lf 7896134304032744914996) (lf 1153018272636338212))) (node (node (lf 11476885643) (lf 34638576115739) (lf 16980549861) (lf 1022435872735952918)) (node (lf 1252047977019793426) (lf 117661570236615) (lf 3457325) (lf 17181728862)) (node (lf 95119098552483) (lf 14027448521) (lf 3383707) (lf 140750106034196)) (node (lf 130304007577741) (lf 9003074083391570215076) (lf 139652339056726) (lf 103365904941104))) (node (node (lf 1216014783430647818) (lf 103916399665325) (lf 25502392428) (lf 124807187529760)) (node (lf 10268893333) (lf 14564270277) (lf 3375437) (lf 1153018271025725452)) (node (lf 11678318759) (lf 119311441748119) (lf 117659287601196) (lf 846777895350632474)) (node (lf 105015240155279) (lf 614443) (lf 138552156323916) (lf 1153029269094957112))) (node (node (lf 5436219409) (lf 139650796044462) (lf 17249067261) (lf 124807187578918)) (node (lf 1812111373) (lf 12249124497688531386380) (lf 3277151) (lf 6493974567954688507918)) (node (lf 15637749927) (lf 14564384921) (lf 112161863598126) (lf 7969822190140798730272)) (node (lf 97318524526737) (lf 8389501005) (lf 1022425976460066828) (lf 1153029269497610302))))))
set_option maxRecDepth 524288 in
private def p14918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3e247bc3b9055523d6053843c826304c40a848f386c6031a478c09b016523be01b805091db21f4468836b018a208a475c183029d23a606688e1012e127425280be91cf019c13f48e580e201bc3bb48e381ce087411e48e18066016a37fc07d00e61bfa46fc2cf0d692376073822a91b712dc24948d98c7a0d5c35948d7804e00a411d48cf8042233a46ac021003e08f2469c0e10475234643e836e919f007c11d48cd804e08ea286c2d50a1904e60968138919706dc0a748c5832e231445a48c981d202e2463c19704b12316215825a9187084c12d48c18a7a117245fc08900a922f62208261041a11ac1f4825a917702bc10c48a787fa229a120c20b048122e600f820486030ba418048b78412096a45ac40d04c611aa459c3ef04b922c600f80b2915f011c18048ad888211aa455c193039107c60c981f09153064c1fc4279883e09e423e48a785420eda44bc47908f610cc44b48a588860eea451c035002d0f7607983dc9143052c1de489f834609622ebc2eb05d2175a44ec48f0939226e1fb81c8913305f40af489787de095244ac0eb0475224e1068226912316ec222847c911f052c20483be911b063c12144fb832e095219bc4fb066d222e0cb87808a7f00e4027446f895e04121ebc0ef04b90e0e29f83d70706150423744d589aa139a237c3db08dd222629e845a910f0d2c3a2488589ea0e0a441c19d03e914a6202852891030d041d548778792113242bc0e7016921460ce8254907721dc3e748318792146e1fe851a8a7f13d424188568a5b02fc250848a8a5310fc1dd4527867a0bb41934523883e114a278c3b5069a13c428543ff87fe116a290c41d08a5146e15083b48a3306241ea432987da0ca2286c295057914161bc844a8a0711544184373872a134a0cdc19b06e51406073883a89d314fc28644bb8a3212ea24fc519093d136e28c84e889b3146426d44b98a4612e2252c5230949135629184d88963135425844f18a0a13c2271c50509c512be28284ae87c3146c1f044ef8a52149a262c529098913ae29484ee899f133c28144dd899e13aa26bc4cf09b9130e28084c2896f140425b44958a5a135a211c5210845007624a801c8927124c00e448b89160072298c2a107fa0c0402281cb026e0eda28bc41f0a2d114e2298530845b05ec116409f8116027a289c3ad0a2521360cb8850908f10844234417882e21323c0c4550f0121060bc884088f3114c23c447b88a611ea23bc45308ed11f6229847c84bb115412e4135876204d214ec3af05390ef61d683bc84ab115412a425788aa095a12cc45504b1096e22a825a877f0eb41df446b88a211aa43fc7d10f9a11243dd45658b1607e42b2429b857a0ebc14d843c90fb0d1c1a4801690f71e443ed82870f8521e614c82ba90ef1f94143879c8f63044c1d547138e2607443d848758eba03f436f48738e6603ec3b0487185ea018c021481d903a141a437c3fb08b512fe28d84be90db0bac1c1428b89a20a2a435c72b0db203fc3ac486987260e12433c39308dd1b3e36786d501fe1d5a367c0fb02021b3a1aec35d0879132626484228a57059434045098a36142224dc52b0936016a1e1c4130785123e291848f0039219619c84fb89f60072246c01d091a04e2299c3630245128629584a08a3b14cc28e842290c7025405f451f8a52147c21144b38726218a24bc4970a5a128a246c4b3091913ee247852309cd12d629184b488eb03b401543dd87260e1427d85050996151c12183dd08e9218e1ca85e4899b133426a84fc90c3135426645118a3614420ebc1f903ad217e22a846b0856095242ec41308dd216e02382a106010a360fc828c90b30b8401544918922007228bc45504f211ea1f0c51707c114c622284768907120c29848578706117e1ec845e89e7019c196443188aa067413c841f04aa10cc23e428f845e0a3a101c53f09e50806101802104010dce0ac81f486db0dcc218836c90ab0bd4179801688b3116429e8853882611c2289c17f02f20ef20adc3b102b51226244851307c1121624284fa89eb14cc27a42ef85e20bbc00b4825904a13d2428c263081a0712287c50f0a85213e1d783b1002d21361cb846e89c3146c270484b8f261d0408086f2908f019c0ce827703e114f6423853c8a1f14a428744df89e614fc26f484989e6211e29f852e8983146c26044918a321242422c295057508b60ee815a8447088c215822c813f06ec027409d813e027421e4781841a095218ec2d7063a0d123bcc43308760daa3b9c7810ee605dc3bc478182e605d43c0484381ce00aa420c12f029d1e660c283d28f2f05ec0bc81c48f2b1e543cb82c90f3120fe33182c50cc91e5616882cd0f2902c604d80b0907b0b6c015483b8136087c0584839809e014441bc40f038912ce29684b2906b05e4097815c906705ec0af4831832e072c0e2825b105f00dc416c08b00a120ae2288405087e11aa264c51f0a521322414c099016d209e2108330898f14fc263482589061502411c2b7002d2086106822a89db13cc150848909da0d320efc11f03be04721ddc3ad0775207e25285230939134e20b846e890f121c26942a5854a005a28ac2e107a90f5e27984f50912120c297854108b20f5c237423987c215042998514846f08e4012823689a3134440ec53f0a790f4600f8025040d0f3e1e7802907a1) (q (ReplayFast.packedGroup 6 0x25f60ce878080c30184194497b881a065c42f4889911211c24b5c2cf12d5240e04b8902864b01cc19246a580ee1a924b8c08b12e12446040891092f305fc0ae485785be215a09cc1650271130e16d84c289270b9424948c584c62312465c1811195239603988e48dff01fc37f48638196218a190c035064125de07288f092330b5448c4941810225024bac2df060d223e221888e908b0b5442242398472214a4b9c1010e6122b613288ac870f0e541c343d987b20e1a23ac18708e925c60c081b7040d0236046805492df034424748a5829a22940a7405d862e01724b6c3e7065925ae18b83349017022c405433187de0fdc1984969811a0c24477492783ca0fe2020c08700d100fe020803f07f10bde02082f691eb0b5c15d41f380de127413a805c83d707cc1f781ea90230224405c037009d1c6e0cc80428a1b1c6c408831510150a4e16482930626249a09dc50d065102a605488f48013002409d49678526253a4b2c2c909210c960198324920701f4066890292c70be419a4689811a1a224b0c1010db5257e24584a1012602f24aec00b009d0aae17082aa92b70b6c15e491b829a246c0a849598112255e185805092ab02240284953852a0b541534951888a0c8a4a7c2c505612536017806d00b5031e05080c6929300d40408050924f0d6c158491184ee250247bc81f11c123a620e847a91b7026c34748cd813a02ca154c2c506260cd214bc2970551215e18582a6905b0f440c988b88077087442b4039807200ec1fc46b585c223da0bcc17912210c9618a805a86430204027431b86360c841fc4323883a11f20f1c323064a0fe20ecc1d903c60fe2352c1a700911a6e00780688d1f03a40594381803e008c1c04685838a20b40e54677807a213a32ac06f11d1189e313868e8c9301bc30b46298c3e035c33345a1875a1682246c48d0d4a0b2435a452b8c5214ac33b437181b6034c317413d8caa0dc446689310c9210e432a813d084e249c4668371036e0894310868f11921a12324c13d119a19542fec64901fa17f209ec65507e6103409e869b039606040e4469b827a00844a4413d875a1034213865506e20fcc21c83b111b604f400f808b039605444788226827b04f4015869b12930e34477469b881a19541b883ad084e249c1f984390762072c0a8822701d21a3c342c69d08921a6a09ec927119a0dc420686550046009c01482c30d0a236c0d2869d0d1e05dc06c8949036e23bc48f867506160c2431386950d320ecc03e813c929323c44a448db87e610e41d683b1084e07240e2891f11b51a1646683710caa1a3c3428655119a18840138371084e10e432480fd0bfa06dc11280b892631a3c342c2870d092336466840d084e19541ce846a91bb0e3415648db844e054206fc0df013202ca466c371081a109c32a846b074a0eb41e7866b0cba1a8e224866684fb09f423e46278c4e085c33a437186e2062e1d6818b119a0f4a26ac29309a91a5e04380350d130c24028466f846e237411d462982e205ac337413d91b604f2246c2d1059a1a8a096c12d0919188631380fb0c91187603a807d0c010dc6206865507e61a2434b81c50396061c1b880e7047517a618582ac86e310e41d683af084e08ac498823d01da03841b8830b05510dc6217843706e20eb44a6862b0c661874314862f0c420d641d985e8929b1a541a5869a9297197c4a4c5fd0202189a34bc1830d1219541d8815d0cfe1a741e086968cc3198430f4947843e2482344c40d0caa109c23583a10d1125160738943830e08ea4a0c03500d11a261d7868911ae0aea3cbc79702b91a261f583f10d12061c196808500ce081249fc48f05f2139c19a4689881a19541f9893f039119ee33d868902ce1a0233dc17502d619ea49fc3eb07e20cb449ec081006a0e34028493b894e02fa49cc6330c460f04315493781f6194249ac66501f61932498c0271261195613282370ca924c6014823c8cab19541cf893108ca1af449384490d8124ce07280b889ab0d5426a493188ca1a4a497c09b016d1956497865508ca18d435c81bb0202182232ac92f08ca09941c680b9016e007c005809b00a2195407e8608925f11943364921875a0ec4490492d80160142495c0cd017d24a636086bd08921a4a493c3ad079d13c61fe82a109e12496353834b0d791986330834b0ccd0c1e1d683af05550b7618382dd0551248e07380b89243060c0a846b98cda1a4c143868a8c831ab435c83590c81247e04d891d806e213a450c4431141135616783130562135419a491b88120eea479c0e311e5246614a82aa922f0b641c0491581c60d8c16c80c700260af21b3c36706d210f2489c70b050e1c3a0bec17d02b92446097814c84ab08440d08254921f0efc0c283ba921b0e541c1488784c222b2403c807110e205a485c12906fe0eaa25ec4890979220609588808a17142427c44e389c6142a484c20d1042089407380b29143102445040c18022002c06088d0814b031c051c0a5014610f2481c9030915241e10881a104b5241607280b29207128405e490180f2122a261c3250575124e1b082bc801b004400680f8865f110c1df432986520cba0fdc493098607ea2d5c27504e216aa45cc0251171001e05e800702ad23fe20f827d08f523f620788a891f703b411d449b8066126a47cc0290409029e0538037049e) (ReplayFast.packedGroup 6 0x40433645118e320c6440445079026203418a871c8a0b1bd43b680ff0e850ae616c88f306c6004c15c41d7831a075a274c35506b21d4a11cc2850fd506e602381b91119063e209818f080608e2266c2d7068912ce08086e688830b5c15e43d3875a0f4a0d0c211034209721c3c039013d0e0e1c9838285d70bac1c343c3816e24bc461428f815e1ca20c8c18f099905964de8191104a05941e48504832311042e184b30b7613a414783c3137a0fec0d485210b5206442da44f1832e097c41b44b389d210942598456851f12cc2dd84e90a4615ca0c8c191051d13a61e185c482cb0594292437f885210941bf80c306dd12ce1e181a88897207442943c3904a26f422583c288b309cc460444b87f609cc22c43c38896144427883c3072626f422083c909d2161c259856704e2097c2ed856107fa011c28d44e987860e5422085b709d211042d782710ae913a64de83c90852109427444f187860e4c1ca89bd088210a4212857b0b9e174413885cb079213a641884f10a0e0ddc27488f906d5144622583c308560e542d48573130203bc4df85ad04e216d2225c9bd104a14f428743c3870626f42208429084a0f2442e85450a86144427783c308961414157837706d616f2412c4410b850dce4128372903b20744184375885210941ba430185420c04453428f851e14dc4374849909211723ccc2db0f3126fe4c2884907fd26f622185c0918323042a08852937711b40d449b985b20af2103c08f040d2216119828889730ba4442448380ce13cc413833f05790596241886e825b05940964007894a12e400349b7805e01624dac1bb101526ce17c895285bf0b7c042847493631f34397834b0f8d02c607280b093530a143ee499f8116081a28dc51b05420c024cbc05312fe068c12d40b5803e02d2264c39110d90b361d684c885470b34151496b80e625aa02ec07300b9265622284788837114420d497b84c625ea4c8c3c90be12546013801f068921a62288868921309fc09048ad881a22b2457c421115d23e615783c2915f019c0f7446f85d2100c45741b988de132a0d6c1ad03720fe2460c48308b90516221814490d3108420d453d8a7a21ba115c20d0456026c484429d856e0a72239c39508e50fa6130878107d2221a0bfc17f02bd219e20c8869104a219a454c03f01f113261e786c087bf00dc4aa428f85d60a3a122c20b01e6108c1c483df0992091244ac067024522461f781c888bf117c1c444238416121421148898ff21ff422487da8dab207c02d450f84ea143a2c6c187112911ce23988250ad70e54436450f883211c21e2c50f0789158e091811f007a01a228fc41904ea230423844c78ff21fc41a5873e880310044444049805e01b402444bb86de0db41a382ba8913008c47c445784f611e2191c32304b9113e01f899e8863098c27d441f89f213f425f84b110c2138a20ec3c90ac5106e206813d11510f86222827c877f10141df4145828a0cba13ec41f04f90f5e36a878905f61e1a1a6c4e30aa90a961bc8505054a0d321ddc2870ebd0d3e0c681f9132d0c8e0cb826c85db0e943c642a387660a8a152c3c7053e0eea138c33d0b1906760ce827704b108fe10689808353264422b8481132206a4191827108ba14d429782030ae6107c28f823f130a0bb42d682a50b690c8e22e81ed0a5d0a3e20d83e0841303cc17641ed898e080c07989a883570fdc0e3415782ae12ec25341a98b5226441048457035209b42188457035209b422e853b090e080411b89b107ae1edc142899483531174297820304f608340d4819d130203bc0f6884705da16d20d4c27b0ae6083422e853b090e14d42758537097e14bc2a98415080207e40c68489035206ac17581370b6a10741918891084a0de4147834e87af0a242a981f90ae508662b581f90a9d08264c8827b1116117429a852f098a13bc10189b11116065c22785970b7602bc4a882190b6a08241eb82ec936308cc2cb49af8506040a147c0ad02020a3c11449ad81e6090e13881910485138e0c78997008e223414281048603138c18049ab84e20644266c0f3134a133412149a987120f7c12149a7806e03e24d2c0f31309268e00580b293430a1c3c7499f815203e2152c067054926760a588a1001e1a124cdc92f01be047a4ccc379069d249e16f82a685db0bac1c442a585da0a921dec2ed124e0a92197c32f13320ef2450c88f1142266617082a6932f011c20181aa932b0e943be498781ce23c24a1c197041a097c12d488b84be222a1c5c2eb07150a9619e832c84f3110c15241ed841a08041e8841f04f223c421281ec8bdf0f242f741ed928608a44c381ec876f0a841db89848a6314242708530930b0ba41c4497d80720142285c685006e072a1dbc50b076d163617684f2880f022c02a42a5880e0eec15283bc828b051400b456784ee25f2227c379089d07d62c6856683db21040f681f5030226124c9c465090116360fc858c9323170c23f85c4931f254c1dd82db0b312636119859a9317024410345a3815e168a4c4c2a70b33243c1ea83ba8a2b08cc2cc45138a260ef428a83be930f052441a81ed03ea26160428206854b05141524983877e243c0a644f3884213ca4c0c19d04ee0972442c867072622142a0497f806e014a475c20d12fe026c41088eb044d25fe1068909029e00940c180b3044d))) (q (ReplayFast.packedGroup 6 0xa043c14477850e26a20ccc40f0332012c0e343d388760a7400b419f81a202fa032c19f00ca010a1e0c4cb10c2121429d845e876703fc3ae43a982ca20821bfc40310b50d661ce847685471b2439480fd0e4500261d9800905450c7e07a821313010b5e04382d7063e1a6c15d435580e62592195c8c902ca2332155c45108aa09a20d3c1a7055600c414f839f074a161a183c1bb04d90b7e018829f0b0d069e15581a7075a0e7c1d282d3879e24a20d3c2ab120a0aac03581a700160fcc4a385cf0b1a20e2155c1a702b60aac16f82d3034e0b8e0ed811c85bf056c0d382df12d2199216fc1a702b601cc03f860f0cb6076c373863a85a7069c005868885571994039807f0c1e196c04f865e83b70ec41d788a2834f069c0ed839b00f2056c33283a90d6d076e217843706de056c0ed83a3074219b20edc1db034e01b403c815b0cca18f435486170d620d641f984390226042c12e864d01e616920edc1a700ee01e42178439086a0ebc21381db05820a6c34383f1075e120c24441a782b617d41d2860882b701d40d382ab00de17cc0ad85f70c3a055c30382d3078217fa0d3c2ab00fa0b7c0d3809f0d310b7e037869705be185415581570c36204c1e0861085bf10bc21b81db05be0e6c1b742df80de1a5c16b85750c3200c41a580df0c150b4e18f83af11e9055e17183d2817b055c05e42ab80f601f430982ab0d2e1a1a04dc2c5092100c634a89750d2a2174169809b060e00c216ec3ad076219ec465852a80630b4c16e816b05be00c419585d101350cae31181010bed0b76169809b05ba248410d869c860f0b741d683b11196174433d42df85a6026c4a382dd8ba214aa169c09b0d2a0b74169803105be1ac418380e711e2193c48180df0c7d0c1e16f8695075a0ebc31782ad06160cac30142df8d2a0eb41d786410d2a0b74018837f0d2a0b74169809b05be0c1c01880db0936142424c801d09ba03f41aa862b130e192a1aac2dd096a039c19d8354896b18b41898630893300c406d801d09ba126224dc69505ba0b4c16f803101b60eb41d7801d09ba0cac2f484998d2a0b7430085ff05521812183c03101b61a5416e83ad075e0c1c15680270616187400e84dd066a180407e810106a90dfe03581a70c3a00d44ab42df85be1a5204dc695075a0ebc04d837f0bd2181a1bfc69501360eb41d782ad0616180c22485fa81370dfc0188695020203f4319809b0ca50dfe018869506fe040407e86250136191a1bfc0310d2a0cac224862f060e009c47880fd0c9d0d5631688f10c990cae080803085bf0eb448c42ab80f601d42fc421581b6033431f41a780fa192209cc64f0ca61124323403d87921682018c355074a1a54195860f075e0eb415582dd0cd614dc32b817107621994168803d12ea199c16f865b0bca01fc01884b512de18dc04c884f006a069c0be8659042a04e2018c6e70c8a12641d683af0bd20ab42fa82f900621a9216fc15b075a24642ed403d8cd61994168861f093617d403c8651007a035406b865d05be199a01ec5370cae19ac0b8803d01fe191201ec3b1075e00f41bf801712be18da328c49b0cd614dc1f983ad07ca069c0e3841c8c830be4156463b886e10e405589b50cbd179632e84490cd514de33585370cba25d435145379242086c32f449b861625221aac695093625d421783eb07e210dc1d6891906d60c9c35786b70d7a1afc189835489cb0ec41d78035002e10dc21c810f021602aa24dc2dd0d290f2e1f583f106590ed619a849b09c90cae1e580570d2a0fac1f8850912ea0b742f2832b0ca218ec06f83fb0a6e0ed231dc69500ae179431d865107e20b741f5832b0c821a5416e89750d2603fc30186010cc61812349c69505ba25d431686310c5e198e18a83548ca317944ba842f086e0daa320c5ff01fe18aa2f2c2dd07d60fc42f2463b8d2a0b7432680570c960c5432583f10d2a0b741f5832b12ea193c217843706d619441aac3550769179619688448bc3207c43145098d2a0eb41d785e887970f2c02b869507d60fc416e832d108a142429bc6a70d660c5435645098d2a25d44228437085e0dac08483fb076b1a5434983b487f719041fd835506ae18ea1fdc6ab06b618fa1dac3ad0bc217941fd845b0a6e14241e483b4879720dc02b8695085e0fac1f88437075a19a430f82dd065a19944228073062e198c41f89750cce0dac06b83550bc20eac32f84650bca0fec43785370a120ed41e58864914f028448e485d875a0ebc15548378d2a026e04d8307004e02ca353c31706321aa234ac6a7035211b44c986949063071c13644418b9e11aa027c9a3009d085610a882883b70ebc220415b82f6076c0ad4825827a0e3a40ec1c10641027e01a809e8c2701bc03d86128ce306a41d683cf0ce1204e1d8817b02b91b9e1d883af007a026c00b46bb849609a2349c3ad075e23722edc5db0cc519de18888448ce31b041d6899085a719c416982d10d6119c646f86ba85bb0eb41d782dc8bb719641e0866a8ba30ec40be45cf843a248a2e5c6c10d4e0ecc33c45af81ea03dc42742e585ca0f4e0c483d28b0f249431a41a78bea196c0d386568af705bc0b986708aeb0ebc1b182bc8ac319e434581a70c11085e33c8693042e18d229ec9310cbd0dfe0508676847b05941bf823c86470c8c12b452587c625b2291c6090c6a) (q (ReplayFast.packedGroup 6 0x15742ec80f3083e26921c5c38b0da616ca1c5c4c5072e105c2a084f50715131613985e287b3167c1ec400389ee13f426284b110c2000c2cd459f87ba1b4c2cf44d3890a151c26943d987b216fa2cfc2450b3d0f662dc83d90b350f7613983dc8bc70f742f1427184e2170a2b7c7910de203f43b4446d81be17ea1ffc7f90fd61fd416787b1021a1c441da876887830ca448a811c870b0e4c2de4271870a1bbc2d483ff04e20f042b943ff88da0ffc0d488fe87ff15bc1ff852f040626922b7c3c10add1bbe2e2845988b216a21c2c5c30b760e1422d85cc870b16d41c8838487b30e44211838a870b212407983d90709116e1c8884910d90e1622d852f040603cc1c243b580e60ed2373c7f90e9e0d5c3fd438b81e60e2a36ec44705351b6e2cc822707d91b6613f884a8d2f1cfc34b87908daf11940e8464d8c9a03ec1dd424190ea1dea105c263118d07c603381f08007082c001824083e310840ff81f08da709cc23946d181be077a365c91104d517d62fa876e8bd31b143c6428588ca17a2113c285044d1b2634e877a8c8b191409046c78dc21cc407f875e8d8b1f5c14387be87e300c414f83f08d871b0c3c542278f0a089c3be423984721f0a325c64b0db50eee1dd875a8d871fa414187d48d7f1d1437b81010f390a2e3b786f701fe1d120f7c2750516143a0acc15903dd164e11985928d6709ec4ca45e18246092c08e457984e609d42bc45378d661cca0e7c713039e074c38342118e8614dc2f08750841f084410782668d7b1d0437980ff0ed50ece1d9872e8d670404372469d8d3a1cba299c09712551446299832887eb0224288405987ea016205ec18301790a76179829c868b0e341a2415d80420572050c1230142005a357c26506411ab61f7832c8d37092c135469589060aea23bc4770d2a1f12038c45104c61a6c07c40018ef61c1403880008d57200c3f282810f9d1aa6414811e83ff07fc0fe802a8ca70a0c38642f585ea1c6a288c92d1209141e329877a87730ee4288850684d709ac13481c104511a1e039807f0e1501de03b80790f9501b603b806c892312443c845fb90d617ec34387248d4f09ec22bc45708f610cc45946a5846e21ea351c07900fe01cc362469d82021b7a000c77b0e0a1d2400087708d3704f405446998f361bd408087428d2f03ec3b440d5819603543a646958ef60a0c3dd469381fe1bc2345c40f03911a1e08086d08c27103c0ca81c68c0b184c302467b8f961ecc3f087510e320bc603882f08cd710cc05546638376101a32ec72b050e1cca32cc9350c59195e3cd874301f61db2329c72f01f61d722ccc77512c21cb2178c0cf0001010e1788042860b08344cb42a38b321e3a113c2810ee9088e1118226829b09540a682a284470c141114651849609aa310c6210cbd166637781010e79102620485988c9b1cb41438730831306242fb464b850e1b821dfc3bf0f1104ce0bd81328c5f18bc3ec46498e6e03ec3b143e787ce226a323c3e31121188e13d812281b303643114645818e048a0d5c3e7035518ce07180c68c37186c31946238c461c7c067872682bf058c0af85fe8c3701ec30d46338c3601fc03b86d684fb020401a827c877f18cc3e9418587aa0f3c0c283be8c2701ec309464183b20802302c6050c25036606980d88c0b01fc302463b92360af600a82bc8c670a1c3de462f93421f02315c17b0055189606a80d70fc512d625a80790db1188e06a80d301961d1a30fc68d0d1610f2163c61d102a0b1c404461d85a20b14407406d80da01e438443258e160c943e4461b8c3601d403e86dc8c371b4c03c87768c33215441346178c2e186403c80730d85186636b806d0e05185e03a807d00de1b1a06cc0d9019a1c8230ac0810055184e47286ff0e1118460c081870451181e3f082870f351816038870285ab0b54015427d84fa01a2301c0e1018d180614a801687e30f941f8830e8bff17fc300817502ce1eaa300c5ff0f4a05ac3dc45ff82d205dc0b987a68547227c00b41d18d9e0a8a000c1d1000117ee07e80fb0d95132e18c84ca8bf30b1418984ca8773141c18b83130e2d0ece1d986de85df05b444e42e1831220f214bc3cf05b621142cc40dd81e61d5a06dc0d701b60374393422d861623ba0d6c12f045a0b841dc8841035a0bbc14b4133826605722fbc085005517d63a280fb0f3913b627689848be70d0419f802a87db0fb43c245e98dda1cec080878c8bcb1fbc39d834b0fed14de38c85370de912ce419813487db12cc39a4305841e053a0a6c21301ea095a05ec21b029901661f383ed060a00e44aa400783f215fa001c8bb015e26ba000c167000e127402c8001000602f22d2c27b112d168608f88e702391636079888c878303cc1e082428b0f014c02a800b116115d6094812b0055146e0af81610052005415d400982e200221dbc3fd0a350c061fe8300868f0ff41db406585ea019214ec347053914de03689b68a570594449422582ca0892113c165044d0ef621083bc8a130594475444388122672115c16504550cbe221832e89bb06dc405409b80fa026a265c0cb012a0d6c002893a865709ac136824f0453059411442b181d20caa002c49f09b2016c00282b0896b01d403e86f48937023402881bf00711266033842104ee220a248c73f02021bc2241c00f002603e223bc4770f26) (ReplayFast.packedGroup 6 0x39a052c1770149039e073828909a211c2099c237040216640fa8133014904061b683ed0246095400b88d1053210cc27d8641044e1662030c9bb090211941ce83a5067e015c030895306da20a436b811703fa0fb2030c9bb090211941d2806110521b5c08b810083fb06a413985a882030fb411b828e80c326ec240846108c611941ce83a5067e015c1b6810100c208dc4dd848100ae0db436b800d131e0a3c1f6827f032622ac0fe815103950a3e1478596820326ec1ce805706da12041d2810100c324bc05c80b700c20474013801311ce0aea080c23713761204230846308ca0e741d286d7020202940068983079e1124151433f93760cfa1bfc4b3038d0d3616482d110090d06247833709ce143415483170e290406080878a867f0e34240432d859e0b243f642bd857a1ca2193c5fd0cbd08ce07e86ea83931cdc11981c885d71ba43b180fd03910af63c3834b0f150a3e0528283051d092632481c882031ce408086ea829f053c1dd423382021ba20ebc201011604f44be41d38c9a08cc3be40c1817202dc46480c080af092402b834d03a6000c1b9825111fe09ec07b838d03ad07be3ac80f30b1d074e1a6824903de015c001837304a223fc13d897b021604241d1839f040208dc0e985950b260ee41c8851b02810ace0cb840d0c8e0f9c1fc42718ece1cec07f86ec83df07bc1c6834c84a31a9c001424980ae11fc1a6404990c6125c02442458e661d8407f86e484171da4349873e83df015c1a6800306e611fc13d85170b4a098c22b823701ee075c1cf810b021208cc0e9c2010fc61f943a6870f0fba1eec1ab81d30b09075e17583ab0082254432241c988ca1e220bdc49f1299053e07e864a8287137c1bf41418f9e1ed43f2871d05e21d4a02bc057048617b426484f709d60e0202bc0570b6904ce1438233026615a2036c06d0d461b8a073c3950b25015e1a6800300ae0984106838d0ace050c4cb820101ce0fa445e810d045621ec280849081cf000c1a68057028605040a78003069a0e9407782610ace0804106838d132e08ac0e481d70b3223c423183a101ce04640bd40e7804e0ca415e80e683af0cb40eb41c98bd21404142417b8f0209541f783f701ce0c9a0a7c20d04c205941c6899708aa241c12d846307420e941f783f307ee0c9c36b80e7088e2332073c165004a039c112898f029d05061308567028607d4100820d071a265c0d483e9117a221c4158119045604342848525028216641a0833f108621ea0a1c26102ca0e341068455081a222c45a89430a06046407a80f70742050c194801705661b7202bc34d0006015c0e481ef041605ec12282510491091610086a4841707241c6805702f60e0c0fa820104160914128c10b01ea043412a83a30a4a2154356885e848b0e0c122820b90f6248c2cc41ef80060d340e4805702f6082c10081ef024e092412582370266075c3554249824e05ec1c6838312660a2c09981d6800f001c2ac41ef80060d341c6838303de094412486a90bf507be001834d02f608040f78270865b219c176c1f90abd09c60bd820108aa0e341c185fb1052178411b86b911920eac234831a8417000c105834c848b24cc1d9420b80ae07240bd81f5040208dc4c687ba83df092c11b84768393015c131897b118a0e34086838b072d04ee11b898d014b1b844b9877c80c3047c41486d680af01841c68455088e119402b8321011a25fc02a8997117e0f2c08e801f0856029202bc46500c205ec11b838d027607bc0e483ef07ee015a0f7c20103dd075e1c9857080af080411b850f0a8a130413a841907420e9419685e900ae0e4c0eb855e83df15c41c986c505d90726100850f0a8213d41d283c30b321b5c0fc80ef130a156209dc201046e07d44c687b68267143c2a4848703de09c4119854e80c3098c0308277108e1264099885080c30e34131819700c225241d2813b039206a41c2826f048a082a1c2c413070a12e42bf43858afa112c2c141c9874a065c13182370352143c2a085bb072617a404588ef116e147209dc40d087e263c1d0832880c310340e581c9030222e424482050bee14641a080610276118431d4289839207dc1444383917e0c84046897f07820eaa1a6c207069a0dce001827b069f26ec474418d8806063420a834e840f000c1a6838306e61204103817b0aca08043e783850b8d081e240888b128609dc0868207067a171c2c584190bd612e42ef43a9867a0e3a103c3ab1286097c46d83a90a56051c47d417b84ee019c423849907a205ec103864487070dcc1c184810b7a08dc28a83930fc90e0e1b985c68703168c4cc43738b8a0e0c2dd434d8b8616ec22d85b485d718cc1c08562851b0dcc175427184ea0a32122c94911de007c32240038b5209c4001847f071a23fc12280f30b5a269427c84fd097e12c443089ad09c6152a122c47f071a23fc45682450ad226ac2c8400387b209c4079841700060f744d284f909fa12fc258886106990f761c685b0800722b4001838d07b9000e079800313490f761ee859c882f0f640d443dd884626942d843d987ba16ea1cbc92f11de12421c5c3811101082610485a884870e54269856a841309c41c5847f11fe16d4079820909fa21841218572869f12f41a7438b84e20f641c581a9115a0e341cb80f3041213e427e84bf096221841a685b0872f)))) (q (q (ReplayFast.packedGroup 6 0x24cc036c033002a015c03680d9014a0aac134826d0d6617840dd81af037a06d404286bf03aa17ec01e898d0d7604c444a83950636078c45c8489040a1a640c48163071e12d430e893e814b015c00a806d00660d4c06c8043092225c404584910d2e1e443a7873f0f4625a4116886302de1fd43f884a700fa2592036c033002a085c02b404b829e010e12981d5136a1f6a019c1d704d209b402b801503860d4c1d1803300860424058810b01ee03d402586e500da1ccc3a687e50fc21c3c431802f062e1b52025c6b307460e7c1b6838f01b620d40a081050261010e01981c30746075c134826d032e015c00a86b300860314414810f022206841458245026221c40d140438066070c1cf81d704d209b40cb8057002a1acc1b6804b03560a2c122813110e20adc05281a102260e8c1c781310086036c082c2b5034604fc2ba404b9266070a019c1c3073e00540958127008a24cc01980ef045a041425684b1040614ec025818080b71eec0b687a08097117c28a4033838624cc0eb826d03820e8c1cf805704d200543598155018a043c0888323034210e402c804b0fca1d843dd87330fc61f8438787a10c4a0b3c3438033062e0bbc02d404b871e0c2c025880707a604c20c0c7330fc60d2c3ef415583860e7c0eb826900ae00540aa81250646068401a81da82ab09a4136819703821acc499839f03560e8c1a9826f0226091c0aa87e50ec21d343f0870f0d0e09c20aac36d055e26341c7830b0096201c09881a3026a05540c04255931a11cc2c942498cf6050434381310ec21d34138870e83af070c0eb81091052005410581c303ae0444084812b0492079412c424980ae070c0eb83a3002a04444ca869f0ff61f6c3f58059042704c4279820e83cb065c29f41d78386015c00a8353073e0e8c0eb89330416042c3ed87c30e9e1fe439f87f50d0e05cc04a82cf0425075e1cf812b1266075c11684c683af1f6c1cf893306da0e3c185830d03ca044c19084e5132a075c350819483cb0494137839f074624cc1c782f9061617940f2831107fd079609883e104a9076e21988d083ab14dc3c141c38492070c35d801508ed070e02b8015049209a414281c30bea17ec12981d500c3031435983ab11e604c4194838f023600d418581a100c1070e02b801504920aac134826d050a065c2f080d90356047c12385070bf6070c36581d5010200d44a481db03ca078c188890b0cae255c17c837d06ea185403f840902c60f3c1638336850b24bc06084331302089a138c097062e238424e84a5033e218c3f188c90e6509563a787110fb61f0c3fd82f10b261ebc18c851b0fe5094e43987828493005443d423392d212420bdc39902f613fa10bc92f046500f61668217007908d600a8057046617ec1c686630d2d08ce41481df044f20a405c81cb1192242c16b836c8427033c29641d586120e3a0e7c1cf0f8a1ea40ea870a841f15e44c641fd894a067a00fc0b9016e007c4ae41e588aa047408f836d0356076c0f18910816b10b443c82bb07f2003c00981e5016a01a20fbc98d0b26243428a41eb8af216ac2bb41d7826217920e9c27102621b1a0e5c829125e04720e4c0970a5906ae1a48213015505360a68259056e0cc20d1c8230651065615b806303c60654052419d884a10a41b74199862e23820c0c413078a214a0acc36d056e0ad409282f504fe0294210819303fe05620afc1a101490546133820f049a21c447640e78326039c0e3414f931a0a342c9413b881a102c4bf413386c20d72098c593072a2632080c0c5134d03e6167834c81cf20d40f540db8356103c0cc86130c020c3a052c87d11da19ac00b40a18f1608cc3b24061853a005a00ac9bb00ae0cfc0308481073a11942318461002a031405080a5022e00dc47780f90042022c12a8431109a05444c78778814b26ec24080a1002a20a402b846108c611941d0839d067e01841d28949049204840528451027a252409080c9046e074c2cb40c9811607844be40a584fe065c12d8779131e09fc0cb825b0ef2254c1378237090211444a480a503ae10440fb81a908e2152424388850b2d0296302884d0bd219343cc87730f2a06a41ca886501b608d43bf40a1802a08dc41489bb090211941ce833f00c20e944bf805300aa101c0078023054e193415e401593761204230846308ca0e841ce8057067e01841d28949023a048c1b6892f11de25fc011802100d6235404580a104ee21344c783d502a2005415d831102be03641df862f05a22192050c8ef004209fc0068193131e05442854061867e26ec02b83a509020e741d0845108ca118c2308061014a20a436b81c9022e045407b85af01420acc0cb84310d0a1de40c0898f026102864dd84810dae095407b80a100ae08dc06489530ef2214410086da81930fb42408285046e0a7436185b5062e194c37c834b0e01029602b8061046e26ec240846108c611941d0839d074a0cfc1b68953014a24bc1e180b9023a0bac483819d0346065c416801f0192260c03483cf0622057c30d8237029e0cb41eb8336814b0cfc4dd8481073a015c1b68061046e1184231846508a20e841d286d7050a072406c80f501ee16bc080826f04ee0464129861702660acc0e58181131e054400a81cb0f320a8c1688237014a26ec24086d708a204ec073831110c9039e17b83f90822) (q (ReplayFast.packedGroup 6 0x19a449b863080a3183430780fb0c15012e1f28427088101262bd8682808720942c3403d8cce034431b4037838202f2019c0310d620d2c316402f8b9615842a8402d8c22267a00bc4a1033d00563b5879301fa1bca000c2370001003604384cc8003005c00a805706a600040068933005e03bc084810d021620444ca802d029e0e341d1839f065214940ce82b512a611ac2ba826701ea03dc0d180330842066a019c20113620a0410c80af0e8100b61d1802c805f003402b8015002e24cc00080330a4200bc122839f006e1af401e810f00c6019c1b6820f056e057a01ec015001a005c0008057006600bc499839f006e0b7c1d183290a4a049401e8467041500f61b4845106ce05442354037802a005c000800d00ae00cc0178933048a0e8c282839f071a0c440888113033a0db429282b512a611ac2ba826702c609dc100818507661a1c07c821904622192019c057002a005c00689330066021422283e108a626541f18111022600da019c00d002e0004017c38d117d003602b8015002e0004006892f003e1244133802f0d66012401e8067006500f60068001002a015c00b892f003e124413380f7005e03d442786b30092119c12784510bc201840618367075617cc019842103361862019c20108ed007e1c6897e801b005400b8001001a007c2fd82530bea04c41c68382803f015c00a8001001a007c0e58227133600cc033826f04a900be1258266805b1f94399874d0e1e1b943f08863062e00bc03986d4801b005402b84450d66030401e85fa8003005c00a805700020034499802d0086042c188812912f626541a9838d07460e7c1ef8329056a254c0f8804b0fca1f7438786e50af205ea021c017002a0004016800d1266015c094840d12f6265409e8451071a0e8c1cf8043021e0ca415a895303e20604025c20f0e8220041a587fe808704940ca836c805b005400b800112f600b4241800d02160424206893300ae26541a9838d07460e7c1ef82f700da06741b6841b039a039c4a982bb052e08440ee804b05861f9c3d687e50e661c3c37287df02d6035418b807305f60cda016c00d0256005400b893300ae00044ca8085071a01440168043021e25ec1d1839f00da073402587e50e661c3c3f087e301ae0c5c02f8073059e1f6c24e81c10376016c247404b8262053c079804b0b1d01b603687e50fba1c3c3f08579062e16e2036c131041e200a021c015002e0034499805700022654042893d0249003602b8015002e1034000897b132a04f4228899b008601b403880c5134e22a44258421001901c600b801500da0e34000899b00ae25ec4ca8123112a2524006884a80db005400b800112f6266c0218057132a0124080893d0245012635f813103a9010e090893d0bf50036107804308ed000600a8017000204344628113022204f4206845100ae04a409580b9001a148413f83bd084225f41cf836d02b20ad4015400d802e103400a8001025202e402b8113021a0444006844507c200de1a9839f071a0e8c1b6819d0976254c28d8297058612240a085ff0cf61a1c0c08593062e1bec37e80cf0391003600b8015000204a405c812b00ae044c086811106a60214462827f027a1034228838d074603244be81e70491000600b801500020e3413188c5009220bc43d4001802e103400a826f027a114402b80010a420e34473827f039610840c9803704a6010c0ea800d115e05744be4037802e005443482e700ae14844c6808f01de0e24242854710a5000600b8015027a114402b806d088a0304000825303aa1f6c4d384670151000600a801700ae01b41f084450182164c04781170906003408c81610002122415d83b901220d12000c0d910f60004233828700e200dc34e408f802e005411a85070cba0a1c05781ee80db005c2068015027a015c1a9827f039a01b40988783011e094c02181d50e66045c08c87bb0e9a244c4318969094e181c24f805c811f20a446480b9039603041b6802703d202d2036c017081a005409e845100ae20ec0f082170ff60e1c35f404b815e1d12024c92f092100f6133801f0d2d00ce3c1876101fa1b9200bc057002a00f435980171052031401980490212043c0888323034210cc0258307049a01b4042c24502620a2a036c87103460e9c476404b807a005c0248111021e0424019808f00ae00543598829029a09640f281d2809300cc024826d0376015c00a803d0d66005c41480430bf61afc35d81150262012c030c39b0a21012e00a83a90755012600b803d00ae005435988290066124402480ef022e04544b483ab0a22012a024c033002a005c4148491011600f40f2804300ae115431085f504b60184219843b07360c2424d831d06d500f600a8057002e00f40888995021209a4414869f0fb61fec10587eb00b20e8c109403d80ae005400b80c5105209a434b89a70921005e00a8057010a00cc052826d036a09a401e806d025206f40d78307011e0e7c1d1836d002e0434085824f01ea03dc02482b503e20dfc0d14049814a09a4019806d011e0214136830700ae005409486b3036a00f41cf8017021606941a9838f05f207dc399874d0dca0124387401780ae0db40da81bd035e005435982ab03560914145813103c60ad415b8871024a18ac00b824702690296019806d0252015c00a808f073e0db41708888810b) (ReplayFast.packedGroup 6 0x1e7a018c70b05f22522014c9770e5e00a43e383a30f960e7c3e787cd06ae0b3c085870b0d0e132c43187c9094e254c26d82f912d500a614f8977005100be4a48049064100b60b28056801f02241cf80011362255c185800f00620152014c39f1361009600083a5073e0db40018251117a081a002c073062a0012011c1710f450036017838d08a200040b2800d08fe22b41d5808d0042000c22289950a42254402b85fb0906045c01b402184c21692006c00d005e0e342d6400d805200bc0068001115a09942068003071a11440d48021008209fc0c98443004601144a48025023a071406180df026e051c11d83010c9a03742d3402380020994456840d0dae1b44455402185d203bc2418985114213e424285470a1e15cc0c985310b810036014802f071a003423184650352000401980210dae037c2d082430ab61734079802c804305942c3805500a6008c01088cf001e2624111403381de25fc2a9802d930a13f425884f909c2011c237802d0dd50036001838d0756023400080330bf6037c1b685a1001a0472019c08d06660ba40778483130a13e427e84e110c200cc234807f00e20ff4201855080ff0cbc110821b029207544c586c90aa616a4140858c80e30bf417f82a1008e1542020c11f0242037c4a486d6806700ec020898711e20f4443d4029800200bc1c6820d04c2159c0388463074206a403f894300520284367820100660bac167861b01be0de4121833909ce129404285430a8213ac27a8351130a0bec078819f0d99021612b826f10a501fe000856702ca03bc07a80f70456261409b8485068e151c03f82430a1e02140a58588810b261427c84e1068e00042b385890b0a16042a68145053a0a7c237407f930a13dc27784eb10ce0a942c4407184c222b444388bd00e208044c3887a80e31a5c09d8490808315bc34b808d0d1222b400580b6807708cc34b402f805e0e8401d804100e2000c2228995071e0d0c18484bb022e11b2038c52106e501061d088ff04f61acc35388e901ee0104311864501c222e423b403b805e00ec1c7833d0b8e090c2db401f803e04ca036c01f089d018e00f81ac80b3007c02c4061803e0ac201fc01f007d00e600f803880bf007c18d405b803e076202bc01f1199014600f81e28097007c0514049803e23f2021c01f013900f600f843c80771714017838f067a24342da403791ea0db2017c02f13760eaa019c99703a100c645082ac804f02dc05c8013004e0a9a017c481075500b61a58106804b007c012402992860c12012c407037e032200fc01f07421a7c012801f0052055c1d0839b014a24a2014c01f004a0e8434f83a3074200a4016804b0d7100b604286b880531a7c344800b00761ae2012c01f07360e8416f401f80620eb4012839d003e0fc4014802f05ca00b4360402f873a0e7c34f85cf0d7100b635b860907920bec2ee4029803e00941ce839f0a45007e00f8025073a1a7a00fc025073a0e7c00f85cf00b61ae200fc439003e198c0dd838d005a09b200fc39d073e0ec400f80370d71007e1ce839f00520c841e5802f0066007c4538651024500a61ce83ad07d60f3c018829f091a0e7c038842f06b200a2019c65900ae0c5c028402f875a0f3c018829f0b96179a014c671075a0f3c21784370872109c0d2813d0cda18d430f86c10cf2034c0b885ef0a3e07ea012c42f086e0f942138029027a0e3401283a5117e11ac01783d105be02e406f826106de000a012c029027a00c414f8439075a0f941d88033075611941e7894b064e23c44978987004a22941124033871a04f4021897f006611943104033811e04f44678054805f0eb404783cf005d00a60198029074a1a7a019c029074a0b7c1d285cf011d00a6048803301be00cc48f802900c610bc21b83f3087210d41d683e50762109c0d3803d06de012402f83cf11962514112879700fe122c25080b9016e009c049829b07f6176c495863f0c721124321405f805200cc48f804907e60f9402f81c480930c8408e4033805200cc453862080670184014806307e60eb41f283b1034e012403680290a7a00a402482df010e01841f5842f090211f41c782f9023210dc217836f034e018c01883b1075e0f2c160803302fa0b7449c834b0681021e0c5853c80db232c40581a5010e189c3cb806c810f061c21c83ad0762232c213866e80931884014c091075600a448f8049013e037c08e404981be021c2e78043085e0474024827d0901012617c8437085e0dbc01e804900e2018c1f583af0622149c4ad848b066e04e425086650c7a1ac446c853280530eac01480a90872229c13583f30872097413d8480815300a41d580a9085e0fac21c869b08fa1202014c3ab005210dc21788a706de0fac240847d0496000a014c0a9085e0fac240847d11a600a408d83ad079e1744018829f075e0f2c15d8661127203ec1a5864e815310e421b80ab05c502960c388e2810b0874042409187e20e3a047c3ad05a501fe03f817702d619f203fc69102d21a02017c07f005d021e1d683b1038208840a9402f87e60f940e38031053e0eb4017408587e60f94490883080ff00c414f83e50762060c452407182b6199403f865a80db19d4096867e809301242bd816d0ce500f610a803c80c700c416482cb0d6101861b8862880bf251c29e405b81d2022c0dd804e80af))) (q (ReplayFast.packedGroup 6 0x3c004871100e6015a004c00f00d600240058013006a255c2634013801e1bc403c8056801f002400e86e7002e058c00c8013001e139c004801d0016131c00680eb07461fec3fa801b0e22020c16a810b0049006e00487f900161cfc00e874f099625ac4d987f2802f004c00487f9003a1d3c005873f012a032c00b4019802600243fc801d0e9e002c39f8095019601bc00b401380120dec3fc400f803a1d3c005873f094a218a004c00f00121fca007c39f00161fec01d87f50922003c00d8791005200743a7873f012a032c189835b0bf202fc38884a71292136c4b1400980160e7c34b8491001e0b6400484dd011611d403287a28013003c002816702ea05b43d787fd00121e8a007c39f0f2200a400e874f00161cfc065800f0e2200ec3fa80130ff60c5c432400f801e004c1cd87f480270b1416487f30fe20a541cf800b10ae1242007c39f0f2200a400e874f00161cfc065848b09221a5c250832100020464431888b06a6000a005c00b00ae002c007802b0ed201ac041871100b61fe400e874f012e1fec373831711ee067a007c05b0ff20b3c00e874f001e034400986f1120212840158769012e0062009c00f00161fe400e874f01a200ac3b4809700621fc4009871106aa129c00cc6e7033d004e015801300160c8408988c70005003e3fc800b01ca058c00c80230de200c43f8802705f2003c3fe883d00ba1fca007c177001e1f6a013c3f50015008e0b1800b01ca00b417c82fb0fe2009c0318859043e008c3fe402d80321fe4167801d0e9e00ac3b4809706761b9c0fe84e6805725dc0054013801625dc02d87f9003a1d3c1a9800b01ca1a843b480970ff60db40cf84a709b600b422283a3120a24cc3fa80130056022402c83f5009e0be44a1896b0e22044c3f581eb005e013426188d7111100ae005805b0ff20d4c00e874f0ed2025c0cf80d100561fc416583a30fea128407286f11202058c11d806e805b002c07286a1005a02e202dc39f001500ae005839f001600ac01886f0805700741b687f906a6002c3a7897712a61da417c8097033e129c26d83a30fea0b3c03c86770669005e00b848a801f05d40b8816b0f861e8c3d781b7001d002e00680e9003a1d3c3c887fb0d42002c1a980b311b60184009809306c224ac3f984a70ade13641cd88570fea1fc4189896680171fec00680e9003a1d3c3c880b311b6004c005809313721fcc1ad856f12561a2425388570fea136414987f0803b00ac3fc801d00ee18cc02f402b80ee0ddc006402980ea016c378401d86a601c403b879100521fd41d5807d06c61fcc162807b0e7e034c0158337003a0be426b807e805701dc01483ab06fa038c0b1802b00ee1e4403d805f0922045c045823880ff259c4a787f10522249a03dc02900ee0eac1b286a100c100a603b802880e301dc014807706221fec3fa83ab062601c203bc0770132241203bc39f0ff20e8c3fa82cf0ff61cfc0878711062e042400087690d260ed417c88bf115a0e3a038c2b90fe501be3ed816902de1ebc41a87a280c71f6c0b780630f4501960b787da80bf037c34b405b8d4201f403d806f0fea1f0c38889490642103c18181b100be016c4a040638fb61a840b4817302ee1ebc3e187fd00c6004c35a405d89aa1fea02bc3a30fe901360ff8193081e1a2c0e2804d028e00aa029c39b00a50156130856680a70e8c0064051808622f2010c47f0041012640c875506ae206a022c8ad00870e941ce800c808309ec104403d902e13a4406403981e606e201bc2ed0b0900ce1b989bb0a4100c618583f4803f00e4032400f843e05e2004c12f12f10016004874b0d1a003c3e6839f0736037c3bd87cf0f961cbc03e80d30062141c34e81150f861c2c08b8317003e1f141b2835f06c61f24162800509fe0e6423b81f3091e029c0b1823d007900c61a9800f0f9a0e7c004874b01be1cbc00fc77b00121d2c07180fb018e1d72007c0090e960ddc00683a30f960b3c3e7801f021e1c2c18b81090eba0ed417c895500162414007401f80121d2c1bb800d003e04241d9401f8012037c3a540098012007c3e580298736003200fc01f0012003200fc0290e16007c004877b11b603a43e7875d062e19541a9835b122e1f22014c01f001200a4190800d1192236c4a18003001200a400f800d11920594346868f0086024c07480810ef603341a9837d06c202fc01587c9094e058c04d4029803e002412088db0019007e004877b0d3a1cbc004877b00521f3407d80090f9e1dec3ae801f06a60d6c3e4803102321f1414187bb01da245a018c75d0012007c1a980bb0f861784001401f80121f3c3bd807d0d1a218c25384ab09b6127c26787c300621f2416c80330e160c5c02e839904ea1f14053824b0002000c0b2801e80670c844a4881d081e06cc00084f100a21a52018c5f900620aa2014c00906660ddc1d5400987461f2c014875d012e0e7c3e787cd06ae067c253849f00121cbc4d880ff0dbe2564185803512a60c92004c39f0f9a1f3c1ab80290eba025c0cf84a7093e0e8c3e580e500121b7c03b8033010606643854033859e03441ab819f094224040b184a709b60cec17d87c710b20f343e84009873e1f34014875d012e1f3c1ab80e501722414005819f0946125425484b7011225544ac804f05f21f1c44781a5079e1f4443f8009043e) (q (ReplayFast.packedGroup 4 0xf8c004842503f2073c41a8513002202c41cf888b083a0122008c0430d4e11dc08581cf106a16940098010802b0804009c27b00250026021851704f61114004801391160002004c0430011001e00382068023001c195400d800e170a005c007071d00261008012800f0e340218001115a0024003803311fe154c2eb8573001606342e4400b935616b2004c00700420002003c0010016010c1c68045001a0e7c003800904c215e4008826112121abc13f8014802325fc46d86d88013010c0044007801a0ddc005838d008a001c02a85ad05d200442a885d304e6063a008c4ed01e616a2006c019001a005c093800b071a011400885c90aae011c1e483b68023154c00885ac8033003400b812700160e3402280070aa2177400885d2802f010c1f4810d00a1004613980388017002c2ea8043071a01141f4826100a20c1413b810d001a08040fa88db0b31002e1c685b1008a001c2aa82e90be2050c4d240078b8a014c00080070016090c2da400780860004022820100221014443838d0af2001400381f9032215b2008c001008a154a005c043080a221c1c6843f08a2019c21084f300160ca41fb82f312a60514294890f00220b6c4bc8575115e0034249806d0096077a009c0370009003e1b98040801700fc00f4009801e002401487908013) (ReplayFast.packedGroup 3 0x2001c007800280030034021845d0a5e000400186b304de07b42d440018b8a003422c851f000a15cc000823f01de159c12f845d0aa614bc200820307b60e22002c275121a15cc000823f01de117429c84af0a6a13bc1068005045e0a0c08180ad045220d424c85b4800b000411f80f7063e113443b83c70b8209e400540038086265423c80030086145c1a780430012111435380f7002a001446788d70c0622642b18069057e073c008839f0079001602180150d4e0d3c23b86ab021600440e7817f0009004600483910b01001602186a708ee042c084800508f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14918 : (runProg 6 (evenMask 217) (s14918,get4 s14918 0) p14918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h56 h64 h78 h91 h96 h106 h109 h110 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4353 u27 27) u56 56) u91 91) u120 120)
  have u66 := (R (R (R (R Z4354 u27 27) u56 56) u91 91) u120 120)
  have u3 := (R (R (R (R Z4355 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4356 u27 27) u56 56) u91 91) u120 120)
  have u14 := (R (R (R (R (R Z4809 u27 27) u56 56) u78 78) u91 91) u120 120)
  have u79 := (R (R (R (R (R Z4962 u15 15) u27 27) u56 56) u91 91) u120 120)
  have u42 := (R (R (R (R (R Z5469 u27 27) u56 56) u91 91) u106 106) u120 120)
  have u45 := (R (R (R (R (R Z5484 u27 27) u56 56) u91 91) u109 109) u120 120)
  have u51 := (R (R (R (R (R Z5499 u27 27) u56 56) u91 91) u115 115) u120 120)
  have u60 := (R (R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120) u124 124)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u49 := (R u57 (R u53 (R u51 Z2518 51) 53) 57)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u59 := (R u60 (R u57 (R u51 Z3001 51) 57) 60)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s14918 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7790 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1230 u96 96) u120 120),(R u53 Z2762 53),Z6006⟩,⟨(R u68 Z361 68),(R u32 Z1611 32),(R (R (R Z3312 u96 96) u120 120) u124 124),Z6442⟩,⟨(R u14 Z663 14),(R Z1949 u46 46),Z3756,Z6938⟩,⟨(R u68 Z1008 68),(R (R Z2292 u106 106) u124 124),(R (R Z5264 u56 56) u120 120),Z7442⟩⟩,⟨⟨(R u68 Z169 68),Z1331,(R u117 Z2848 117),Z6114⟩,⟨(R u65 Z424 65),(R u42 Z1729 42),Z3422,(R (R Z6568 u30 30) u64 64)⟩,⟨(R (R u79 Z755 79) u111 111),Z2013,Z3840,Z7042⟩,⟨(R u117 Z1067 117),(R u112 (R u110 Z2494 110) 112),(R (R Z5404 u56 56) u120 120),(R Z7521 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z1470 u30 30) u61 61),(R u121 Z2979 121),(R Z6222 u111 111)⟩,⟨Z523,(R (R Z1817 u67 67) u115 115),Z3540,(R Z6710 u64 64)⟩,⟨Z892,(R u112 Z2065 112),Z3882,(R Z7144 u64 64)⟩,⟨Z1119,(R u51 Z2623 51),(R (R (R (R Z5495 u27 27) u56 56) u91 91) u120 120),(R Z7650 u30 30)⟩⟩,⟨⟨(R u79 Z316 79),Z1533,(R u110 Z3196 110),Z6318⟩,⟨(R u68 Z580 68),(R u68 Z1860 68),Z3675,(R Z6829 u30 30)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z2223,Z5163,(R Z7352 u64 64)⟩,⟨Z1164,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z5719,(R Z7722 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7822 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1235,(R u117 Z2786 117),(R Z6026 u64 64)⟩,⟨(R u68 Z371 68),(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3341,Z6486⟩,⟨(R u79 Z732 79),(R u110 Z1965 110),Z3780,Z6976⟩,⟨(R u68 Z1015 68),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R Z5299 u56 56) u120 120),(R Z7447 u30 30)⟩⟩,⟨⟨(R u68 Z173 68),Z1338,(R u121 Z2933 121),Z6138⟩,⟨(R u65 Z431 65),(R Z1761 u66 66),Z3428,Z6630⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z2025 u111 111),Z3861,(R Z7072 u30 30)⟩,⟨(R Z1098 u30 30),(R u112 Z2499 112),(R (R (R (R Z5427 u27 27) u56 56) u91 91) u120 120),(R Z7577 u64 64)⟩⟩,⟨⟨(R Z251 u2 2),Z1475,(R u60 Z3072 60),(R Z6254 u30 30)⟩,⟨Z546,(R u4 Z1831 4),Z3593,(R Z6738 u30 30)⟩,⟨Z905,(R u121 Z2125 121),Z3886,(R Z7201 u64 64)⟩,⟨Z1126,(R u60 (R u51 Z2668 51) 60),(R (R Z5528 u56 56) u120 120),(R Z7672 u64 64)⟩⟩,⟨⟨(R Z330 u67 67),(R (R Z1549 u78 78) u96 96),(R u110 Z3204 110),(R Z6338 u111 111)⟩,⟨(R u68 Z587 68),(R u53 (R u45 Z1879 45) 53),Z3692,(R Z6842 u30 30)⟩,⟨(R u4 Z978 4),Z2235,(R (R Z5193 u27 27) u91 91),(R (R Z7361 u30 30) u64 64)⟩,⟨Z1175,(R u117 Z2741 117),(R (R Z5803 u56 56) u120 120),(R Z7736 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7834 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1279 121),Z2806,Z6050⟩,⟨(R u68 Z379 68),Z1659,Z3355,Z6526⟩,⟨(R u79 Z737 79),Z1977,Z3789,(R (R Z7000 u30 30) u64 64)⟩,⟨(R u53 Z1038 53),(R u45 Z2412 45),(R (R Z5315 u27 27) u91 91),(R (R Z7452 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R u32 Z1406 32),(R u121 Z2937 121),(R Z6158 u111 111)⟩,⟨(R (R Z487 u66 66) u78 78),(R Z1787 u3 3),Z3458,Z6654⟩,⟨(R u65 Z845 65),(R Z2029 u111 111),Z3874,(R Z7118 u30 30)⟩,⟨Z1105,(R u121 (R u117 Z2551 117) 121),(R (R Z5453 u27 27) u91 91),(R Z7604 u64 64)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z1481,(R u121 (R u117 Z3136 117) 121),(R Z6282 u111 111)⟩,⟨(R u4 Z555 4),(R u4 Z1837 4),Z3614,(R Z6778 u64 64)⟩,⟨(R Z914 u66 66),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R Z5096 u27 27) u91 91),(R Z7282 u64 64)⟩,⟨Z1135,(R (R (R Z2714 u115 115) u120 120) u124 124),Z5557,(R Z7687 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R u32 Z1555 32),(R (R (R Z3233 u59 59) u61 61) u64 64),Z6354⟩,⟨(R u45 (R u14 Z606 14) 45),(R u117 Z1907 117),Z3713,(R (R Z6847 u30 30) u64 64)⟩,⟨(R u4 Z986 4),Z2239,(R (R Z5213 u27 27) u91 91),(R Z7422 u64 64)⟩,⟨Z1179,(R u117 Z2747 117),(R (R Z5859 u56 56) u120 120),(R (R Z7747 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z7848 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R Z1311 u30 30) u58 58),(R u53 Z2821 53),Z6082⟩,⟨(R u65 Z415 65),(R u65 Z1698 65),Z3375,(R Z6546 u30 30)⟩,⟨(R u79 Z745 79),Z1995,Z3823,(R Z7026 u64 64)⟩,⟨(R u117 Z1059 117),(R (R Z2426 u15 15) u48 48),(R (R Z5325 u27 27) u91 91),Z7477⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z1443 u91 91) u96 96) u124 124),(R u121 Z2943 121),Z6190⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z1813 u67 67),Z3501,(R Z6678 u111 111)⟩,⟨(R Z885 u2 2),(R (R Z2055 u48 48) u56 56),Z3878,(R Z7132 u30 30)⟩,⟨Z1115,Z2602,(R (R Z5463 u27 27) u91 91),Z7641⟩⟩,⟨⟨(R (R Z302 u3 3) u15 15),Z1497,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z6298⟩,⟨(R u4 Z563 4),(R u68 Z1853 68),Z3645,(R Z6792 u64 64)⟩,⟨Z944,Z2198,(R (R Z5134 u56 56) u120 120),(R Z7306 u64 64)⟩,⟨Z1158,(R u53 Z2724 53),Z5662,(R Z7695 u30 30)⟩⟩,⟨⟨(R u4 Z347 4),Z1594,(R Z3260 u111 111),(R Z6398 u64 64)⟩,⟨(R (R Z650 u78 78) u109 109),Z1924,Z3738,Z6886⟩,⟨(R u68 Z999 68),(R u60 (R u42 Z2245 42) 60),(R (R Z5231 u56 56) u120 120),Z7432⟩,⟨(R u32 Z1184 32),(R u117 Z2752 117),Z5982,(R (R Z7762 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7795 u64 64) u111 111),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1232 u96 96) u120 120),(R u53 Z2763 53),Z6010⟩,⟨(R u68 Z365 68),(R u32 Z1612 32),Z3331,Z6450⟩,⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z1954,Z3757,Z6940⟩,⟨(R u68 Z1010 68),(R (R (R u45 (R Z2316 u41 41) 45) u46 46) u61 61),Z5279,(R Z7443 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z1335,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61),Z6118⟩,⟨(R u65 Z427 65),(R Z1735 u2 2),Z3424,Z6606⟩,⟨(R (R u79 Z756 79) u111 111),Z2016,Z3854,(R Z7058 u30 30)⟩,⟨(R u117 Z1069 117),(R u112 (R u110 Z2495 110) 112),(R (R Z5414 u56 56) u120 120),(R (R Z7530 u30 30) u64 64)⟩⟩,⟨⟨Z225,(R (R Z1471 u30 30) u61 61),(R u121 Z2981 121),Z6226⟩,⟨(R u79 Z526 79),Z1818,Z3550,Z6716⟩,⟨Z895,(R u112 Z2067 112),Z3883,(R Z7162 u64 64)⟩,⟨Z1122,(R (R u51 (R Z2634 u49 49) 51) u59 59),(R (R (R (R Z5504 u27 27) u56 56) u91 91) u120 120),(R (R Z7651 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z322 79),Z1535,(R u110 Z3198 110),Z6322⟩,⟨(R u68 Z581 68),(R u68 Z1863 68),Z3677,Z6833⟩,⟨Z970,Z2224,(R (R Z5179 u56 56) u120 120),(R Z7356 u30 30)⟩,⟨Z1165,(R u117 Z2737 117),(R (R Z5721 u56 56) u120 120),(R Z7726 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7824 u111 111),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1242 57),(R u117 Z2787 117),Z6030⟩,⟨(R u68 Z372 68),(R (R u32 (R Z1629 u30 30) 32) u64 64),Z3351,(R Z6490 u64 64)⟩,⟨(R u79 Z733 79),(R u110 Z1968 110),Z3782,(R Z6981 u64 64)⟩,⟨(R u68 Z1016 68),(R (R u45 (R Z2321 u41 41) 45) u61 61),(R (R Z5308 u56 56) u120 120),(R Z7448 u30 30)⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z1339,(R u121 Z2934 121),Z6142⟩,⟨Z436,(R (R Z1762 u66 66) u106 106),Z3430,Z6634⟩,⟨(R u112 (R u79 Z793 79) 112),Z2026,Z3866,(R Z7081 u64 64)⟩,⟨(R Z1100 u30 30),(R u112 (R Z2505 u111 111) 112),(R (R Z5430 u27 27) u91 91),Z7586⟩⟩,⟨⟨Z264,Z1476,(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),Z6266⟩,⟨(R u4 Z548 4),(R u4 Z1833 4),Z3595,(R Z6747 u64 64)⟩,⟨Z908,(R u42 Z2151 42),(R (R Z5058 u27 27) u91 91),(R Z7237 u64 64)⟩,⟨Z1127,(R u51 Z2670 51),Z5530,(R Z7677 u64 64)⟩⟩,⟨⟨Z334,(R (R Z1550 u78 78) u96 96),Z3206,Z6342⟩,⟨(R u68 Z589 68),(R u53 (R u45 Z1885 45) 53),Z3696,(R Z6843 u30 30)⟩,⟨(R u4 Z980 4),(R Z2236 u111 111),(R (R Z5204 u56 56) u120 120),(R Z7369 u64 64)⟩,⟨Z1176,(R u117 Z2742 117),(R (R Z5812 u56 56) u120 120),(R (R Z7740 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7841 u64 64) u111 111),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),(R u53 (R u51 Z2817 51) 53),Z6054⟩,⟨Z387,(R u1 Z1663 1),Z3357,(R Z6530 u64 64)⟩,⟨(R u79 Z739 79),Z1982,Z3801,(R Z7008 u64 64)⟩,⟨(R u117 Z1053 117),(R u45 Z2413 45),(R (R Z5316 u27 27) u91 91),(R Z7460 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R u60 (R u32 Z1407 32) 60),(R u121 Z2938 121),Z6162⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z1792,Z3489,(R Z6662 u111 111)⟩,⟨(R u65 Z851 65),Z2030,Z3875,(R Z7127 u64 64)⟩,⟨Z1110,Z2576,(R (R Z5455 u27 27) u91 91),(R Z7622 u64 64)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z1487,(R u121 (R u117 Z3142 117) 121),Z6286⟩,⟨(R u4 Z557 4),(R u4 Z1838 4),Z3619,Z6781⟩,⟨(R Z915 u66 66),Z2189,(R (R (R (R Z5098 u27 27) u56 56) u91 91) u120 120),(R (R Z7291 u64 64) u111 111)⟩,⟨Z1137,(R (R Z2716 u115 115) u124 124),(R (R Z5573 u56 56) u120 120),(R Z7691 u30 30)⟩⟩,⟨⟨(R u4 Z341 4),(R u32 Z1557 32),(R (R (R Z3234 u59 59) u61 61) u64 64),Z6358⟩,⟨(R u45 (R u14 Z609 14) 45),(R u117 Z1909 117),Z3733,(R Z6855 u64 64)⟩,⟨(R u4 Z987 4),(R Z2240 u111 111),(R (R (R (R Z5218 u27 27) u56 56) u91 91) u120 120),Z7423⟩,⟨Z1180,(R u117 Z2748 117),Z5954,(R (R Z7753 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z7852 u64 64) u111 111),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1325,(R u53 Z2822 53),Z6094⟩,⟨(R u65 Z418 65),(R u65 Z1700 65),Z3382,(R Z6550 u30 30)⟩,⟨(R u79 Z748 79),Z2007,Z3830,(R Z7028 u111 111)⟩,⟨(R u117 Z1062 117),(R u112 (R u110 Z2491 110) 112),(R (R Z5326 u27 27) u91 91),(R Z7478 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u121 Z2944 121),Z6206⟩,⟨Z493,(R (R Z1814 u67 67) u115 115),Z3503,Z6682⟩,⟨(R Z887 u2 2),(R (R Z2056 u48 48) u56 56),Z3879,(R (R Z7134 u30 30) u111 111)⟩,⟨Z1116,Z2607,(R (R (R (R Z5477 u27 27) u56 56) u91 91) u120 120),(R Z7642 u64 64)⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),Z1498,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z6302⟩,⟨(R u4 Z564 4),(R u68 Z1854 68),Z3647,(R Z6819 u30 30)⟩,⟨(R (R Z966 u67 67) u115 115),Z2207,(R (R Z5144 u56 56) u120 120),(R Z7333 u30 30)⟩,⟨Z1161,(R u53 Z2728 53),Z5678,(R (R Z7696 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R u79 Z1595 79),(R Z3261 u111 111),Z6402⟩,⟨(R u14 Z653 14),Z1937,Z3739,(R Z6916 u64 64)⟩,⟨(R u68 Z1002 68),(R u60 (R u42 Z2256 42) 60),Z5233,(R Z7433 u64 64)⟩,⟨(R Z1205 u56 56),(R u53 Z2758 53),Z5986,(R (R (R Z7767 u30 30) u64 64) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7810,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1233 u96 96) u120 120),(R u117 Z2784 117),(R Z6018 u111 111)⟩,⟨(R u68 Z366 68),(R u32 Z1614 32),Z3337,(R Z6454 u30 30)⟩,⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R u110 Z1959 110),Z3763,(R Z6945 u64 64)⟩,⟨(R u68 Z1012 68),(R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61),(R (R Z5281 u56 56) u120 120),(R Z7444 u30 30)⟩⟩,⟨⟨(R u68 Z171 68),Z1336,(R u121 Z2930 121),Z6126⟩,⟨(R u65 Z428 65),Z1744,Z3425,Z6622⟩,⟨(R (R u79 Z757 79) u111 111),Z2022,Z3859,(R Z7067 u64 64)⟩,⟨Z1076,(R u112 (R u110 Z2496 110) 112),(R (R Z5422 u27 27) u91 91),Z7567⟩⟩,⟨⟨Z228,(R (R Z1472 u30 30) u61 61),(R u121 Z3037 121),Z6234⟩,⟨(R u79 Z532 79),(R u4 Z1825 4),Z3566,Z6719⟩,⟨Z899,(R Z2079 u120 120),Z3884,(R (R Z7171 u64 64) u111 111)⟩,⟨Z1124,(R (R u51 (R Z2639 u49 49) 51) u59 59),(R (R (R (R Z5505 u27 27) u56 56) u91 91) u120 120),(R Z7659 u64 64)⟩⟩,⟨⟨Z323,Z1544,(R u110 Z3200 110),Z6326⟩,⟨(R u68 Z583 68),(R u68 Z1864 68),Z3689,(R Z6838 u64 64)⟩,⟨(R u4 Z973 4),Z2225,(R (R Z5188 u56 56) u120 120),(R Z7357 u30 30)⟩,⟨Z1169,(R u117 Z2738 117),Z5723,(R (R Z7731 u64 64) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7831 u64 64) u111 111),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1268 121),(R u117 Z2788 117),Z6038⟩,⟨(R u68 Z373 68),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3352,(R Z6492 u64 64)⟩,⟨(R u79 Z734 79),(R u110 Z1970 110),Z3784,(R Z6982 u30 30)⟩,⟨(R u53 Z1027 53),(R u112 (R u110 Z2388 110) 112),(R (R Z5309 u56 56) u120 120),(R (R Z7450 u30 30) u111 111)⟩⟩,⟨⟨Z175,Z1340,(R u121 Z2935 121),Z6146⟩,⟨Z440,(R (R Z1763 u66 66) u106 106),Z3451,(R Z6642 u111 111)⟩,⟨(R u1 Z814 1),(R Z2027 u111 111),Z3868,(R Z7108 u30 30)⟩,⟨Z1103,(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z5450 u27 27) u56 56) u91 91) u120 120),(R Z7587 u64 64)⟩⟩,⟨⟨Z270,Z1478,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z6270⟩,⟨(R u4 Z551 4),(R u4 Z1834 4),Z3596,(R Z6754 u30 30)⟩,⟨(R Z911 u66 66),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R Z5069 u56 56) u120 120),(R Z7247 u64 64)⟩,⟨Z1129,(R u60 (R u51 Z2675 51) 60),(R (R Z5538 u56 56) u120 120),(R Z7681 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z1552 u78 78) u96 96),Z3211,(R Z6346 u64 64)⟩,⟨(R u68 Z592 68),(R u117 Z1900 117),Z3707,(R (R Z6845 u30 30) u111 111)⟩,⟨(R u4 Z982 4),(R Z2237 u111 111),(R (R Z5208 u27 27) u91 91),(R Z7387 u64 64)⟩,⟨Z1177,(R u117 Z2744 117),(R (R Z5813 u56 56) u120 120),(R Z7743 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7842 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1288,(R u53 (R u51 Z2819 51) 53),Z6074⟩,⟨(R u1 Z389 1),(R u65 Z1689 65),Z3359,(R Z6538 u30 30)⟩,⟨(R u79 Z742 79),Z1984,Z3803,Z7017⟩,⟨(R u117 Z1056 117),(R u45 Z2415 45),(R (R Z5318 u27 27) u91 91),Z7462⟩⟩,⟨⟨(R u65 Z202 65),(R u60 (R u32 Z1413 32) 60),(R u121 Z2939 121),(R Z6166 u64 64)⟩,⟨(R (R Z490 u66 66) u106 106),Z1796,Z3491,Z6666⟩,⟨Z859,(R Z2052 u48 48),Z3876,(R Z7128 u30 30)⟩,⟨Z1113,(R (R Z2581 u49 49) u58 58),(R (R (R (R Z5460 u27 27) u56 56) u91 91) u120 120),(R (R Z7631 u64 64) u111 111)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z1495,(R u121 (R u117 Z3149 117) 121),(R Z6290 u64 64)⟩,⟨(R u4 Z560 4),(R u68 Z1848 68),Z3620,(R Z6783 u30 30)⟩,⟨Z917,Z2194,(R (R Z5101 u27 27) u91 91),(R Z7292 u64 64)⟩,⟨Z1146,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R Z5583 u56 56) u120 120),(R Z7692 u30 30)⟩⟩,⟨⟨(R u4 Z345 4),(R u32 Z1562 32),(R (R Z3237 u59 59) u61 61),(R Z6362 u30 30)⟩,⟨(R u79 Z637 79),(R u117 Z1913 117),Z3735,(R Z6873 u64 64)⟩,⟨(R u4 Z989 4),(R Z2241 u111 111),(R (R Z5220 u27 27) u91 91),(R Z7424 u30 30)⟩,⟨Z1181,(R u117 Z2749 117),Z5970,(R (R Z7758 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z1326,(R u117 Z2846 117),Z6102⟩,⟨(R u65 Z421 65),Z1706,Z3385,(R Z6562 u30 30)⟩,⟨(R (R u79 Z753 79) u111 111),Z2009,Z3835,(R (R Z7035 u64 64) u111 111)⟩,⟨(R u117 Z1064 117),(R u112 (R u110 Z2492 110) 112),Z5362,(R (R Z7487 u64 64) u111 111)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z1446 u96 96) u124 124),(R u121 Z2945 121),Z6210⟩,⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z1815 u67 67) u115 115),Z3527,(R Z6686 u64 64)⟩,⟨(R Z890 u2 2),(R u112 Z2058 112),Z3880,(R Z7135 u30 30)⟩,⟨Z1117,Z2608,(R (R Z5479 u27 27) u91 91),(R Z7646 u30 30)⟩⟩,⟨⟨(R (R Z306 u3 3) u15 15),Z1499,(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) u64 64),Z6306⟩,⟨(R u4 Z566 4),(R u68 Z1857 68),Z3651,Z6823⟩,⟨(R (R (R Z967 u67 67) u91 91) u115 115),Z2217,Z5147,(R Z7342 u64 64)⟩,⟨Z1162,(R u53 Z2729 53),(R (R Z5694 u56 56) u120 120),(R Z7704 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R u79 Z1599 79),(R Z3263 u111 111),Z6406⟩,⟨(R u14 Z654 14),(R Z1945 u46 46),Z3741,(R Z6931 u64 64)⟩,⟨(R u68 Z1004 68),(R u112 Z2273 112),Z5249,(R Z7434 u30 30)⟩,⟨Z1209,(R u53 Z2759 53),(R Z5990 u30 30),(R (R Z7768 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7816 u64 64) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1234 u96 96) u120 120),(R u117 Z2785 117),Z6022⟩,⟨(R u68 Z367 68),(R u32 Z1623 32),Z3339,Z6470⟩,⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R u110 Z1961 110),Z3775,(R Z6970 u64 64)⟩,⟨(R u68 Z1013 68),(R (R (R u45 Z2319 45) u46 46) u61 61),Z5283,(R Z7445 u30 30)⟩⟩,⟨⟨(R u68 Z172 68),Z1337,(R u121 Z2932 121),(R Z6130 u30 30)⟩,⟨(R u65 Z430 65),(R (R Z1760 u66 66) u106 106),Z3427,(R Z6626 u64 64)⟩,⟨Z758,(R Z2024 u111 111),Z3860,Z7071⟩,⟨Z1088,(R u112 Z2498 112),(R (R Z5425 u27 27) u91 91),Z7576⟩⟩,⟨⟨(R u14 Z248 14),Z1474,(R (R (R Z3050 u91 91) u115 115) u124 124),Z6250⟩,⟨(R (R Z543 u67 67) u91 91),(R u4 Z1828 4),Z3589,Z6725⟩,⟨Z901,(R u121 Z2123 121),Z3885,Z7191⟩,⟨Z1125,Z2666,(R (R Z5508 u27 27) u91 91),(R Z7666 u64 64)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z1547 u78 78) u96 96),(R u110 Z3203 110),Z6330⟩,⟨(R u68 Z586 68),Z1871,Z3691,(R Z6839 u30 30)⟩,⟨(R u4 Z976 4),Z2230,(R (R Z5189 u56 56) u120 120),(R (R Z7359 u30 30) u111 111)⟩,⟨Z1173,(R u117 Z2740 117),(R (R Z5739 u56 56) u120 120),(R Z7732 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7832 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1270 121),(R u117 Z2789 117),Z6042⟩,⟨(R u68 Z377 68),(R (R u32 (R Z1632 u30 30) 32) u64 64),Z3353,(R Z6494 u30 30)⟩,⟨(R u79 Z736 79),Z1973,Z3787,(R Z6991 u64 64)⟩,⟨(R u53 Z1032 53),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R (R Z5313 u27 27) u91 91),(R Z7451 u30 30)⟩⟩,⟨⟨(R u1 Z176 1),Z1394,(R u121 Z2936 121),Z6150⟩,⟨(R u42 (R u14 Z459 14) 42),Z1765,Z3456,(R Z6650 u64 64)⟩,⟨(R u65 Z840 65),(R Z2028 u111 111),Z3873,(R Z7117 u64 64)⟩,⟨Z1104,(R u121 (R u117 Z2550 117) 121),(R (R Z5452 u27 27) u91 91),(R (R Z7596 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z1479,(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z6274⟩,⟨(R u4 Z554 4),(R u4 Z1836 4),Z3613,(R Z6769 u30 30)⟩,⟨(R Z913 u66 66),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R Z5084 u56 56) u120 120),(R (R Z7256 u30 30) u64 64)⟩,⟨Z1134,(R (R (R Z2713 u115 115) u120 120) u124 124),Z5540,(R (R Z7686 u64 64) u111 111)⟩⟩,⟨⟨(R u4 Z339 4),Z1553,(R (R (R Z3232 u59 59) u61 61) u64 64),Z6350⟩,⟨Z599,(R u117 Z1903 117),Z3710,(R Z6846 u30 30)⟩,⟨(R u4 Z984 4),(R Z2238 u111 111),(R (R Z5210 u27 27) u91 91),(R (R Z7396 u64 64) u111 111)⟩,⟨Z1178,(R u117 Z2745 117),(R (R Z5858 u56 56) u120 120),(R (R Z7745 u30 30) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7847 u64 64) u111 111),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1302,(R u53 Z2820 53),Z6078⟩,⟨(R u1 Z398 1),(R u65 Z1692 65),Z3373,(R Z6542 u30 30)⟩,⟨(R u79 Z743 79),Z1986,Z3806,(R Z7021 u64 64)⟩,⟨(R u117 Z1058 117),Z2418,(R (R (R (R Z5323 u27 27) u56 56) u91 91) u120 120),Z7466⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z1442 u91 91) u96 96) u124 124),(R u121 Z2942 121),Z6174⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z1802,Z3495,(R Z6670 u64 64)⟩,⟨Z864,(R Z2053 u56 56),Z3877,(R Z7131 u30 30)⟩,⟨Z1114,(R (R Z2585 u49 49) u58 58),(R (R Z5462 u27 27) u91 91),(R Z7633 u30 30)⟩⟩,⟨⟨Z281,Z1496,Z3158,Z6294⟩,⟨(R u4 Z561 4),(R u68 Z1851 68),Z3633,Z6787⟩,⟨(R (R Z938 u3 3) u27 27),Z2196,(R (R Z5111 u56 56) u120 120),(R Z7297 u30 30)⟩,⟨Z1153,(R u53 Z2721 53),(R (R Z5659 u56 56) u120 120),(R (R Z7694 u30 30) u111 111)⟩⟩,⟨⟨(R u4 Z346 4),(R u79 Z1593 79),(R Z3258 u111 111),Z6394⟩,⟨(R u79 Z639 79),(R Z1919 u109 109),Z3737,(R (R Z6882 u64 64) u111 111)⟩,⟨(R u4 Z990 4),Z2242,(R (R Z5221 u27 27) u91 91),Z7428⟩,⟨Z1182,(R u117 Z2751 117),Z5978,(R (R Z7760 u30 30) u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1328,(R u117 Z2847 117),Z6110⟩,⟨(R u65 Z422 65),Z1712,Z3386,(R (R Z6566 u30 30) u64 64)⟩,⟨(R (R u79 Z754 79) u111 111),Z2010,Z3837,Z7038⟩,⟨(R u117 Z1065 117),(R u112 (R u110 Z2493 110) 112),Z5364,(R Z7511 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z1459,(R u121 Z2977 121),Z6214⟩,⟨(R (R Z515 u3 3) u15 15),(R (R Z1816 u67 67) u115 115),Z3531,(R (R Z6706 u64 64) u111 111)⟩,⟨Z891,(R u112 Z2061 112),Z3881,(R (R Z7136 u30 30) u64 64)⟩,⟨Z1118,Z2611,(R (R Z5480 u27 27) u91 91),(R (R Z7649 u30 30) u111 111)⟩⟩,⟨⟨(R (R Z307 u3 3) u15 15),Z1531,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z6310 u30 30)⟩,⟨(R u68 Z574 68),(R u68 Z1859 68),Z3671,(R Z6828 u64 64)⟩,⟨(R (R (R Z968 u67 67) u91 91) u115 115),Z2219,(R (R Z5161 u56 56) u120 120),(R Z7343 u30 30)⟩,⟨Z1163,(R u53 Z2735 53),(R (R Z5703 u56 56) u120 120),(R Z7711 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z1601 u91 91) u96 96),(R u112 Z3293 112),(R Z6410 u30 30)⟩,⟨(R u14 Z657 14),(R Z1948 u46 46),Z3754,Z6934⟩,⟨(R u68 Z1006 68),(R u112 Z2275 112),(R (R Z5254 u56 56) u120 120),Z7439⟩,⟨Z1211,(R u53 Z2761 53),Z6002,(R Z7775 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14918 ok14918)
