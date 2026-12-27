import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473729) (lf 7674701303260138422298) (lf 90119)) (node (lf 99517413499043) (lf 116554273030172) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 138546787516470) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 792724800526483494) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2885902347) (lf 3391851) (lf 891816092124102704) (lf 2885902347)) (node (lf 90673421184014633310388236) (lf 963857189192777758) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1022435875822960708) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 1135006070465789957) (lf 140753059151976) (lf 12013723795)) (node (lf 12550824083) (lf 1035922479141044268) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1035944469373648980) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17181638840) (lf 1153040261258608652) (lf 17181638840) (lf 17181638840))) (node (node (lf 85232590831888008332066826) (lf 954857684640038940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 1026919678603984948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 999917878962077846) (lf 103363489062924) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211535) (lf 1153022669609173012) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3391821) (lf 846773497975144484) (lf 1597579)) (node (lf 127004935774371) (lf 126450683035676) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393167559) (lf 8486430117691059191866) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960214593576) (lf 103365905178672) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 990900781484392496) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8486313016404165951532) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1035940071327137868) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718415) (lf 140752723771472) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 1035940071326973957) (lf 140752388079678) (lf 810731505810817156)) (node (lf 103916265447573) (lf 927840484519755828) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1135024762163822678) (lf 14430150867) (lf 14430150867)) (node (lf 141304224653533) (lf 7010456380421731205134) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 34636696870927) (lf 98962489376796) (lf 34636696870927) (lf 34636696870927)) (node (lf 516151) (lf 102262098051126) (lf 516151) (lf 516151)) (node (lf 1558312547387064394) (lf 124807187382286) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162395) (lf 990910675210141716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3424599) (lf 846773498109362214) (lf 581639)) (node (lf 7046897705) (lf 139646433361948) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 102261024571450) (lf 7047028807) (lf 7047028807)) (node (lf 1007659) (lf 855785090914435128) (lf 1007659) (lf 1007659))) (node (node (lf 711647915559436422) (lf 3506559) (lf 1044938479991849016) (lf 711647915559436422)) (node (lf 4228177935) (lf 837764095133827116) (lf 4228177935) (lf 4228177935)) (node (lf 12322920480632667160590) (lf 8412679181188222074958) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 846758103201513484) (lf 974947) (lf 974947))) (node (node (lf 7895918115861830975622) (lf 138547525812320) (lf 1153049061244076102) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 8486340042399976734772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 1144039658134208602) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358756543) (lf 120958896685070) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218076303) (lf 138546787041308) (lf 122606218076303) (lf 122606218076303)) (node (lf 17047216314) (lf 113257214492726) (lf 17047216314) (lf 17047216314)) (node (lf 122609909481630) (lf 1022431474555158548) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211559) (lf 7674674279463350894614) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3473761) (lf 999903582021468198) (lf 1646727)) (node (lf 483371) (lf 1134993975837900830) (lf 483371) (lf 483371)) (node (lf 15638143177) (lf 9371981919621785370682) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 15235514556) (lf 1663147) (lf 1663147))) (node (node (lf 1187981) (lf 117656804573212) (lf 140750240579646) (lf 1187981)) (node (lf 11879678120) (lf 927836088755142700) (lf 11879678120) (lf 11879678120)) (node (lf 131406606491791) (lf 1035941171509903438) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566517) (lf 1153022669072302092) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 918821190502694940) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 954862083492184116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12618104419557713788998) (lf 9298194966416557129828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3482023) (lf 1153003977911222292) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 112156629106716) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 126450683035702) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1022425977399590938) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 1153011674895384602) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3424579) (lf 990899680496353306) (lf 548875)) (node (lf 125905692598437) (lf 116555749425180) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 7822338323837052616762) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 138001327112230) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3408241) (lf 122058408591408) (lf 13624254603)) (node (lf 97318390292645) (lf 1026907583170740254) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 963882476483821644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 140752723673156) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 126450682740741) (lf 999907981678657598) (lf 7748434236364146507923)) (node (lf 11363446580124630417428) (lf 1026915279752134700) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 941365585509941392) (lf 1026937270790029396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 140752387670028) (lf 1040507) (lf 1040507))) (node (node (lf 86871821664394) (lf 1026915279751708700) (lf 86871821664394) (lf 86871821664394)) (node (lf 139100905971885) (lf 9371981916323250487348) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287348809) (lf 1022431474018287628) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178773) (lf 120958896734228) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 936852087592583204) (lf 7158066364012550996100)) (node (lf 126455112851590) (lf 125351037239324) (lf 126455112851590) (lf 126455112851590)) (node (lf 127007486173379) (lf 954865381624414266) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 1022424879364341808) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3375485) (lf 999913478297354288) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 9298185946023162839116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 15235530972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813060) (lf 1035944469373550597) (lf 8560226106682844512324) (lf 954862087250813060)) (node (lf 846777897163571348) (lf 98962489393204) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134419) (lf 1035945569556414550) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606910172) (lf 846767998940528654) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10671579279) (lf 1135006070465789980) (lf 10671579279) (lf 10671579279)) (node (lf 1040447) (lf 954875276826345526) (lf 1040447) (lf 1040447)) (node (lf 139103053717709) (lf 1022431474152505358) (lf 139103053717709) (lf 139103053717709)) (node (lf 3391773) (lf 140752253517844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3293529) (lf 8560081975002093977638) (lf 1630343)) (node (lf 15637749927) (lf 8412490003615593103390) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1144016568389943354) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 104466221916222) (lf 1941731) (lf 1941731))) (node (node (lf 927828394254614662) (lf 86863432089607) (lf 990899682509619256) (lf 927828394254614662)) (node (lf 11142328850567661961230) (lf 9297996777246626889772) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 122609573945543) (lf 9371909873022863589454) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 990876589812301836) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 126452763590758) (lf 140752254009424) (lf 1253401)) (node (lf 3825655861) (lf 7822338320538517733428) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 139646433362010) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118423230) (lf 7969849201842958352398) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122608365592719) (lf 954865381221548060) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021652528) (lf 116554675683382) (lf 175926021652528) (lf 175926021652528)) (node (lf 23623114832) (lf 1022401787874983958) (lf 23623114832) (lf 23623114832)) (node (lf 3440941) (lf 140750106050582) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3391845) (lf 1153035864956862502) (lf 1384593)) (node (lf 12550774955) (lf 837756399626174494) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 7822347340931912024140) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 127558584074344) (lf 8389533805) (lf 8389533805))) (node (node (lf 1712273) (lf 126452897726492) (lf 140750777450566) (lf 1712273)) (node (lf 97318323159184) (lf 954857685445673004) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297806) (lf 9372081009808703979598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800679) (lf 122058408296460) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 86867458637852) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 963869282746941492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110882003) (lf 1135033558256975974) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 7231862348601457147924) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 1135019264605519900) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 125351037239350) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 124809469181978) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 846773497304055834) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 117654187327516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 8486421110491804434490) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071983720075411622) (lf 1022431475763118118) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7674701315354766327856) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1144001175227203614) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 124809469542470) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 139647037456438) (lf 999913479236878398) (lf 46731190542357)) (node (lf 11363716796102272647188) (lf 1026915280557473836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912656949392) (lf 1135023662652325972) (lf 114912656949392) (lf 114912656949392)) (node (lf 2089211) (lf 7010429358823966933006) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 1144008871808172060) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 918836583665713206) (lf 138551150198956) (lf 138551150198956)) (node (lf 12691760790363645214744) (lf 140752723214348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293461) (lf 7674701299961603538964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3457359) (lf 140750106165284) (lf 565253)) (node (lf 3288670247) (lf 139646433230876) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 954865383100809274) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1022435874480783408) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3473789) (lf 122060556075056) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 94564442882092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9371981929517390020684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225344864161882050265136) (lf 127558584352872) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 47832447049751) (lf 126450683035653) (lf 140752253911108) (lf 47832447049751)) (node (lf 31339772796951) (lf 1135006070465806388) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 9372081014206750490710) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7010555459613533536270) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 113254932594716) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 1035940071326974006) (lf 69823216705591) (lf 69823216705591)) (node (lf 16913244364) (lf 140752723230734) (lf 16913244364) (lf 16913244364)) (node (lf 3522845) (lf 1153006177068728342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598033) (lf 3440987) (lf 1153022670817132582) (lf 598033)) (node (lf 12416589993) (lf 837756396002263070) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 1135009369001033786) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 124807724630084) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 9060139036) (lf 140752388030520) (lf 5435957263)) (node (lf 401453) (lf 918828888023990316) (lf 401453) (lf 401453)) (node (lf 122609573945487) (lf 1135020364117262414) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056403) (lf 7010510422517748121612) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 1144040758250029158) (lf 140752388292696) (lf 3825410069)) (node (lf 3825639465) (lf 918833287546896436) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 1144039658134208608) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249059068) (lf 1153030365788028942) (lf 17249059068) (lf 17249059068))) (node (node (lf 1294488) (lf 1026922976333217820) (lf 1294488) (lf 1294488)) (node (lf 21475295280) (lf 117653784674358) (lf 21475295280) (lf 21475295280)) (node (lf 811043) (lf 1022424877619511318) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 1153025968278323222) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3359079) (lf 1044957170481561638) (lf 1646761)) (node (lf 837764100167843978) (lf 918821191845249054) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 8412643151291691417676) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1022424880303865918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 139646432673799) (lf 120960776110168) (lf 1812111379)) (node (lf 3557187619) (lf 9371900847131911159852) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412365) (lf 9371909876321398472788) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 999903580276637708) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 86868935032860) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399648923) (lf 98962489688116) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 16845865059) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 1153012774004375572) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 113255738097692) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 139646433230902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040516) (lf 103365099675684) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440955) (lf 846777895350632474) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 140752253567002) (lf 1204359)) (node (lf 56628540153895) (lf 1135024762163740700) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 7822347331036307374138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 828759095103651888) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42333143965709) (lf 3424627) (lf 8560145030894435418160) (lf 42333143965709)) (node (lf 130304007577765) (lf 7600869300864496861228) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 112157702963276) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 124809335406672) (lf 1040495) (lf 1040495))) (node (node (lf 83418980840614172431630340) (lf 102263641866298) (lf 1153040264614051902) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 9298194935630231552044) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 117655261102166) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 7305586271203111387150) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132597465100) (lf 927840484519739420) (lf 156132597465100) (lf 156132597465100)) (node (lf 4228341815) (lf 102260621656118) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 1022408384407977998) (lf 14564384921) (lf 14564384921)) (node (lf 3227927) (lf 990899680093700116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3342673) (lf 1153035864822644772) (lf 1613957)) (node (lf 3825541157) (lf 126451354222620) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8486466146488078221370) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 140752723509296) (lf 909387) (lf 909387))) (node (node (lf 5301854223) (lf 3383707) (lf 855787295641944120) (lf 5301854223)) (node (lf 3288653839) (lf 1144008871808253996) (lf 3288653839) (lf 3288653839)) (node (lf 44535523139599) (lf 954876376740692046) (lf 44535523139599) (lf 44535523139599)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 118207768879251) (lf 139646433181703) (lf 1153040265150922822) (lf 118207768879251)) (node (lf 65424767508503) (lf 7822257255745224917044) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486623764) (lf 138546787385434) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832075838) (lf 8560081961807954444302) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14966841503) (lf 6442893340) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672799) (lf 113255738097718) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609976598687) (lf 1022413882368851988) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227941) (lf 7010555464011580047382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 140750106181670) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 86867458834462) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 124808529936464) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 113254932381703) (lf 972881985733853246) (lf 9731956877)) (node (lf 401425) (lf 9371864818334892130348) (lf 401425) (lf 401425)) (node (lf 122609439694991) (lf 113257214640206) (lf 122609439694991) (lf 122609439694991)) (node (lf 1728691) (lf 990888684440387596) (lf 1728691) (lf 1728691))) (node (node (lf 1253527) (lf 774706000279355420) (lf 140753059430504) (lf 1253527)) (node (lf 12416622745) (lf 927840486801653812) (lf 12416622745) (lf 12416622745)) (node (lf 990909030104334484) (lf 138546787516512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260675) (lf 122060555796494) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 927853678659469340) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 117655261069366) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 1022408385213284378) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 140752387751958) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3539303) (lf 990893084902883376) (lf 1812045835)) (node (lf 26941055082509) (lf 954849988864278558) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 9371873843126332932172) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 138003474792510) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 1035914782559158277) (lf 127558114312296) (lf 10403094675)) (node (lf 12550840499) (lf 963864885774172204) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 116555749474388) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248755897) (lf 1153030365653811212) (lf 17248755897) (lf 17248755897))) (node (node (lf 50031738740763) (lf 94561624227868) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 1026919677798645812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976533143) (lf 1022407284762116108) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 990888684977258516) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 113257214492700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 1144039658134208566) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 124809335046180) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 936852086921494554) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3506497) (lf 990896381961420826) (lf 548871)) (node (lf 125905692565667) (lf 116554675683356) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 139646433361974) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 1022418281623388198) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3457387) (lf 936852088397889584) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 86867861782558) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386436) (lf 954875278705459276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 124809335308356) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 1135006070465789959) (lf 7674728344649111994430) (lf 14161207443)) (node (lf 837768498751226002) (lf 94565516918828) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858317001) (lf 116555749523540) (lf 114912858317001) (lf 114912858317001)) (node (lf 15571026104) (lf 122060555780108) (lf 15571026104) (lf 15571026104))) (node (node (lf 85232590957988797898440714) (lf 963864884028997660) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399665325) (lf 9371972909123995729972) (lf 103916399665325) (lf 103916399665325)) (node (lf 999917328870719638) (lf 124807187365900) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244303) (lf 855787293226024980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3440973) (lf 7010555471708161441828) (lf 1335443)) (node (lf 92370185240710) (lf 7516930076) (lf 92370185240710) (lf 92370185240710)) (node (lf 127007486189767) (lf 927843785336537146) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 138001327194160) (lf 15638257893) (lf 15638257893))) (node (node (lf 112709673787531) (lf 3449251) (lf 999907980739133488) (lf 112709673787531)) (node (lf 130304812884133) (lf 810742498443296812) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 112157703012428) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630414) (lf 124809335472216) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 954846693886673028) (lf 963883579015348302) (lf 1153049060707205182) (lf 954846693886673028)) (node (lf 101716973625493) (lf 954862082686631988) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1144031961552781398) (lf 14295916739) (lf 14295916739)) (node (lf 141304224653501) (lf 990876589946519566) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636696838159) (lf 1026919677798285340) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 1135009369000722486) (lf 4228309023) (lf 4228309023)) (node (lf 1558312547387064346) (lf 1022421578547707918) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195163) (lf 1153040261795479572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171591) (lf 3178841) (lf 7010555472807673069606) (lf 1171591)) (node (lf 11342766245) (lf 1144052852273938460) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1035930175722438714) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022421581366280248) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 140750106329144) (lf 7600770206283894702214)) (node (lf 11142112670088564097038) (lf 8412553061706957799468) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858300615) (lf 8486466157483194499150) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 1153002877862707212) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 139647037456480) (lf 8560262142076933308496) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 837768494254080052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 126451354222682) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773386943) (lf 122058408312846) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592731) (lf 139646432886812) (lf 122608365592731) (lf 122608365592731)) (node (lf 17047216286) (lf 1135020364117164086) (lf 17047216286) (lf 17047216286)) (node (lf 139652943691934) (lf 124809334915092) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309863) (lf 1153022669743390742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3490145) (lf 1153025969352065062) (lf 1187973)) (node (lf 3959775267) (lf 1144001175226859550) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 1135009369001164858) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 14899708003) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 9060483100) (lf 972885284268736580) (lf 11879456909)) (node (lf 97318323159184) (lf 9298086849239174463532) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297862) (lf 9298194954321929224270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852564565) (lf 855787292689154060) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877013) (lf 927828389891653660) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 954862084565925940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12618104419557713788950) (lf 9371981942711529554020) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 990876590349172756) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 7516930102) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1022431474957811738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 7010510430214329516058) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 1153029267081691162) (lf 286739)) (node (lf 125906229502117) (lf 1135023662652096540) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 7896125300132025040954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999238) (lf 1022421580158320678) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403045515) (lf 3441009) (lf 1044938479454978096) (lf 10403045515)) (node (lf 103915728511147) (lf 1035914782559698974) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301387) (lf 963882476886474828) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523751535) (lf 1022431477910601798) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 9060614198) (lf 1153030369009254462) (lf 1220629)) (node (lf 11363716797751741530148) (lf 94565516967980) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 941365585509941392) (lf 9371972926716181774420) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 1153049057351761932) (lf 1007707) (lf 1007707))) (node (node (lf 102265185853586) (lf 1035922479140667420) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916332548268) (lf 1135006070466281524) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332287348761) (lf 1022435872064864268) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 122058408362004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3359055) (lf 120958896865316) (lf 106501)) (node (lf 126455045701766) (lf 126450683084828) (lf 126455045701766) (lf 126455045701766)) (node (lf 127008023044291) (lf 954865382027067450) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 1022425978875985968) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 3391869) (lf 1153035865627951152) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 918828887084285996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 9371972922318135263308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 127558584336488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1144030862041055237) (lf 8560262135479863541828) (lf 1237015)) (node (lf 828761849185206420) (lf 1026919677798301748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 963886882651390098) (lf 9298194958719975735382) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1153060609606910140) (lf 990883187016384526) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12819095707) (lf 1144013269854748700) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 963882476215304246) (lf 8523341855) (lf 8523341855)) (node (lf 138553297895628) (lf 124809334865934) (lf 138553297895628) (lf 138553297895628)) (node (lf 3440925) (lf 140752387735572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 204807) (lf 3342681) (lf 1153018272770555942) (lf 204807)) (node (lf 11879653541) (lf 9371720695450234617886) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1026922976333529146) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 124807321976894) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 94560953008133) (lf 990906279579484216) (lf 1187857)) (node (lf 11142328850567661928462) (lf 9371783753541599313964) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405666967751) (lf 113256140849230) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 1153006176397639692) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1135033558256893957) (lf 140752388227152) (lf 1677910037)) (node (lf 31339772813353) (lf 7896125296833490157620) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237829) (lf 1144052852273938522) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445881521099197104318) (lf 990896381156114446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 963872580610506780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 21475344440) (lf 116555749425206) (lf 21475344440) (lf 21475344440)) (node (lf 827491) (lf 1022413882503069718) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 7674701301061115166742) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3424613) (lf 1153040263003439142) (lf 1646737)) (node (lf 11611234443) (lf 9371783745845017919518) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 7896134317226884448332) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 17181409379) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 7516422149) (lf 120960239239248) (lf 14027202705)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 963886874932985940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800663) (lf 140750105968652) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 86867861291036) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 963869283820683316) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441748167) (lf 1144040757645934694) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 990882087907393556) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 1144026463994478620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 126450683084854) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132933) (lf 138003608715290) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309881) (lf 7010555466210603302938) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 990910675612794906) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1026938369496236060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 918836586081779770) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 124809335062566) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3539313) (lf 7969849220534656024624) (lf 1155085)) (node (lf 103915460059277) (lf 1134993975838375966) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 9371909871923351961676) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 927843783054671877) (lf 8560226103384309628990) (lf 46732801187861)) (node (lf 103916265447603) (lf 9298185928430976794668) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 1144030862041284692) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 990873291411587086) (lf 2056379) (lf 2056379))) (node (node (lf 156132597514260) (lf 98959670804508) (lf 156132597514260) (lf 156132597514260)) (node (lf 1135011022429913260) (lf 927843783054671926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12691792317210438467608) (lf 1022398488803180558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326229) (lf 990896381558767636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3490127) (lf 7674701308757696561188) (lf 1155205)) (node (lf 3825541159) (lf 125351842578460) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9371900854828492554298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 124809335144496) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3506557) (lf 140752253747248) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1026915279751790636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1135019264605814860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 17181925598) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 7516930053) (lf 8560226107782356140102) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 1144013269854765108) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327403610133) (lf 125351037239386) (lf 64327403610133) (lf 64327403610133)) (node (lf 1720444884832141422) (lf 7674638246268285353998) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14966579351) (lf 116553870131228) (lf 14966579351) (lf 14966579351)) (node (lf 8523341883) (lf 112157702848566) (lf 8523341883) (lf 8523341883)) (node (lf 138553297895628) (lf 140754333843470) (lf 138553297895628) (lf 138553297895628)) (node (lf 3522847) (lf 7674593214670058078230) (lf 3522847) (lf 3522847)))) (node (node (node (lf 335897) (lf 3473755) (lf 855787294433984550) (lf 335897)) (node (lf 15637815465) (lf 918821190502891550) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1144016568389992506) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 138001864163396) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 102263641554972) (lf 882809993186279486) (lf 3288473613)) (node (lf 7583703085) (lf 918828888426643500) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 1144027563506221134) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 6789194529629104635916) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 138546787516421) (lf 127558248792168) (lf 5972893717)) (node (lf 3825639449) (lf 9298077846437966217268) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573217476) (lf 126451354222688) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 990906276760911886) (lf 3162371) (lf 3162371))) (node (node (lf 1294480) (lf 102262098051100) (lf 1294480) (lf 1294480)) (node (lf 1597507) (lf 117654187327542) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1022431474689376278) (lf 1876195) (lf 1876195)) (node (lf 3440943) (lf 990900779739562006) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7379454317793767374980) (lf 3408231) (lf 140752387883046) (lf 7379454317793767374980)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 8486430127586663841868) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1022425979815510078) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 139647037456412) (lf 122060287737944) (lf 1812127763)) (node (lf 3959873587) (lf 963864884297777196) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 116554675732564) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 1153025967607234572) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 1134993975837704220) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916399583387) (lf 98963563429940) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 6789194534027151147028) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 113256140750876) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1035953265466703926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 124807187562532) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473723) (lf 990893083426488346) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 140752387784730) (lf 1335431)) (node (lf 3691307043) (lf 1144031961552699420) (lf 3691307043) (lf 3691307043)) (node (lf 98531217821732469624815622) (lf 7896134307331279798330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1022418282294476848) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217805837) (lf 3473779) (lf 1153025970023153712) (lf 42334217805837)) (node (lf 103915728511117) (lf 7896017206044386557996) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 1135019264605634636) (lf 130306960662733) (lf 130306960662733)) (node (lf 909391) (lf 122059750137936) (lf 909391) (lf 909391))) (node (node (lf 83418980840616371656237060) (lf 102262098051077) (lf 122060556189758) (lf 83418980840616371656237060)) (node (lf 103915996995733) (lf 9371981911925203976236) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839151171) (lf 1144031961552732246) (lf 5839151171) (lf 5839151171)) (node (lf 208915598884980) (lf 1153003977508569102) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1302559) (lf 954862082686615580) (lf 1302559) (lf 1302559)) (node (lf 516155) (lf 102261024309302) (lf 516155) (lf 516155)) (node (lf 14564368585) (lf 1022413881966198798) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 1153030366190682132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3375445) (lf 1153040262869221412) (lf 122887)) (node (lf 7046766629) (lf 1135033558256893980) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 963872582355566650) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 103366441852984) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 936852088934760504) (lf 81605370651179753903570950)) (node (lf 4228259855) (lf 7527109346167288709164) (lf 4228259855) (lf 4228259855)) (node (lf 44535523106831) (lf 954876377143345230) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 7010402336126691033100) (lf 958563) (lf 958563))) (node (node (lf 118208171548823) (lf 126450683084805) (lf 122060556255302) (lf 118208171548823)) (node (lf 34638307680295) (lf 7896044232040197341236) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308434414017740820) (lf 139646433230938) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 1153018271159943182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014032031895) (lf 125351036895260) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341855) (lf 113256140750902) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 103364025933844) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260709) (lf 7969786155846221561878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3375457) (lf 7674701309857208188966) (lf 1187975)) (node (lf 368683) (lf 86867861487646) (lf 368683) (lf 368683)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 118759873077336) (lf 1859755) (lf 1859755))) (node (node (lf 1187983) (lf 113258757996572) (lf 120959031279678) (lf 1187983)) (node (lf 925745) (lf 927836087278747692) (lf 925745) (lf 925745)) (node (lf 131406606491847) (lf 1135020364117311566) (lf 131406606491847) (lf 131406606491847)) (node (lf 137454121795762) (lf 1153018271025725452) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12416393367) (lf 810734797835190300) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 9298086853637220974644) (lf 101716906541208) (lf 101716906541208)) (node (lf 990910679573102740) (lf 139646433362016) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293443) (lf 140752253468686) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 954875276826345500) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1144031961552699446) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1022418280818081818) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 1153049058022850582) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 1153022671488221232) (lf 2885787659)) (node (lf 59926403915789) (lf 954849989938020382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7896161338824648720460) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 124809469476926) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 954857684640038917) (lf 17181671612) (lf 12013707411)) (node (lf 12148170915) (lf 9371909854331165917228) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 1135023662652145748) (lf 62128917192777) (lf 62128917192777)) (node (lf 15638143161) (lf 990906276626694156) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738707987) (lf 837764092583575580) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 98963563479092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999917878962176198) (lf 1022408384273760268) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260685) (lf 1153018271562596372) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414891845003001860) (lf 1135020364117164060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 126451354222646) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 124809469263908) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 120958896783386) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 999903581216161818) (lf 155659)) (node (lf 125906229436579) (lf 1026937269984591900) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 1144052852273938486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 103365233893414) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3285391) (lf 972880885416919088) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 86868935524382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 9298113888429124780108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 124809469526084) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 125351036895237) (lf 990899682912272446) (lf 12013756563)) (node (lf 1482805) (lf 1135001672419590188) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1135023662652194900) (lf 114912858316945) (lf 114912858316945)) (node (lf 140753059381432) (lf 1044956069225103372) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 102815008776339) (lf 94564040146972) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 1035926877858742324) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 882808890990297108) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3457357) (lf 990888686051000356) (lf 1597587)) (node (lf 1035920284480454790) (lf 138546787336220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 9298086856935755857978) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 855780692867924016) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3187075) (lf 1153030368069730352) (lf 112711552835723)) (node (lf 130303739076749) (lf 9297969755648862617644) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1135019264605683788) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 124809469689944) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230218758660702340) (lf 1035941170838618117) (lf 990900782826569796) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 963869282075590708) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1026938370301657174) (lf 14295916691) (lf 14295916691)) (node (lf 141304224522429) (lf 1153006176531857422) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1288063580369010710) (lf 1035926877187244060) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8523341879) (lf 1144016568389681206) (lf 8523341879) (lf 8523341879)) (node (lf 1558312547386998810) (lf 1022424877082640398) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3277083) (lf 122060555845652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3211609) (lf 7674638259462424887334) (lf 1237127)) (node (lf 11879653543) (lf 774706000950558750) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 102262098313274) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1022424879901212728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 126452897726469) (lf 7674701319752812838968) (lf 927820697673220230)) (node (lf 11142328850567661961254) (lf 8486340038001930223660) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 122609573945547) (lf 963883577471844430) (lf 122609573945547) (lf 122609573945547)) (node (lf 974899) (lf 1153003977374351372) (lf 974899) (lf 974899))) (node (node (lf 963857191877664902) (lf 1035953265466703877) (lf 1153040265822011472) (lf 963857191877664902)) (node (lf 93696104730988573316399126) (lf 9371783757939645825076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330785989) (lf 1135033558256894042) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118554334) (lf 1044938477173276686) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 105014031999119) (lf 918836583665713180) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228325425) (lf 1144027563506122806) (lf 4228325425) (lf 4228325425)) (node (lf 193520556769360) (lf 124809469132820) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375405) (lf 855787293360242710) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1153030367398641702) (lf 1253509)) (node (lf 3959775243) (lf 7600896314765679738910) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1144016568390123578) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 16846143676) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 125351036682245) (lf 120959433932868) (lf 14026940557)) (node (lf 11879678096) (lf 9371873825534146887724) (lf 11879678096) (lf 11879678096)) (node (lf 8191291231262545068174) (lf 1135020364117442638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852564533) (lf 936852085981970444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1515673) (lf 954849988058529820) (lf 1515673) (lf 1515673)) (node (lf 11585104751532957843482) (lf 9371900851529957670964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12618104419557713690646) (lf 1135032458745348196) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3547567) (lf 1153006176934510612) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1035940071326973980) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 138546787336246) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1022435873004388378) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 990883187821690906) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 1153030366593335322) (lf 548883)) (node (lf 6641602578041397330052) (lf 1144030862041055260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167501956) (lf 918836585008037946) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071984270166999206) (lf 1022424878693253158) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11476885643) (lf 3457393) (lf 140750106263600) (lf 11476885643)) (node (lf 97318390292621) (lf 86868935573534) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 8486466156383682871372) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1022435875957178438) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004465171) (lf 138547525812278) (lf 7969930293024530235454) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 1135001672419639340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912791199888) (lf 1035944470044786772) (lf 114912791199888) (lf 114912791199888)) (node (lf 1007675) (lf 6124985643284297842702) (lf 1007675) (lf 1007675))) (node (node (lf 102265185853578) (lf 94565516541980) (lf 102265185853578) (lf 102265185853578)) (node (lf 1135011022429913260) (lf 1144013269855240244) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332287332377) (lf 124809334849548) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 1044938477575929876) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3408207) (lf 122058408493092) (lf 172037)) (node (lf 1384489) (lf 7516979228) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 8412670162993851039802) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 936845486160740400) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 999917876343930928) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 927836086473244716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1035940071998275660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 17181728988) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447000599) (lf 1144030862041055239) (lf 1153040265016705092) (lf 47832447000599)) (node (lf 846776247694688404) (lf 1035926877187260468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1744981) (lf 1135024762163953750) (lf 1744981) (lf 1744981)) (node (lf 1153060609606779068) (lf 1153012773601722382) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14966579355) (lf 102258474139676) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 112156629106742) (lf 4228341815) (lf 4228341815)) (node (lf 14832795852) (lf 124809469083662) (lf 14832795852) (lf 14832795852)) (node (lf 3473693) (lf 1153049057888632852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204805) (lf 3359067) (lf 846777896155938854) (lf 204805)) (node (lf 12416524453) (lf 810734800788160542) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1035930175722487866) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 138001461510206) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 98959536390149) (lf 122060556140600) (lf 1140973581)) (node (lf 11142328850567259275278) (lf 7822338316140471222316) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 114912858267791) (lf 1035941170838716494) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 846766899294666764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 1144040757645852677) (lf 1153049061915164752) (lf 3825410071)) (node (lf 3825655849) (lf 918833286070501428) (lf 3825655849) (lf 3825655849)) (node (lf 121510599237781) (lf 125351842578528) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555359906676926) (lf 999903580410855438) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10604445840) (lf 102260621656092) (lf 10604445840) (lf 10604445840)) (node (lf 21475344432) (lf 1135023662652096566) (lf 21475344432) (lf 21475344432)) (node (lf 843875) (lf 103364160151574) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 990896381692985366) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3457381) (lf 122060555993126) (lf 1384601)) (node (lf 12550758563) (lf 7822338308443889827870) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 927853679464792140) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 17181728956) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 7516422151) (lf 122059750867024) (lf 1204243)) (node (lf 3691421747) (lf 8486457131592242069548) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092016033906830) (lf 8412679184486756958292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800631) (lf 7674701295563557027852) (lf 8523800631) (lf 8523800631))) (node (node (lf 32437673631771) (lf 1026907583170199580) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 9298122882434240004148) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748119) (lf 9372081023002843512934) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 1153011674492731412) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 954876376337989660) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 7516979254) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 1044959918455324698) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359035) (lf 990888685379911706) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 122060555894810) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1035945568885194780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 9298077849736501100602) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 124809469280294) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143932939) (lf 3359091) (lf 990896383437815856) (lf 42333143932939)) (node (lf 103915728511141) (lf 1144001175227334686) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 112156629221452) (lf 121510062301381) (lf 121510062301381)) (node (lf 909415) (lf 140752723689542) (lf 909415) (lf 909415))) (node (node (lf 83417800140907063963435012) (lf 102261024309253) (lf 1153035866567475262) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 9371972904725949218860) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 9372081013107238862932) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 1153002877996924942) (lf 2072701) (lf 2072701))) (node (node (lf 156132597514252) (lf 837768490630152220) (lf 156132597514252) (lf 156132597514252)) (node (lf 138551150149804) (lf 954865381221548086) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564384981) (lf 1022399588314824718) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 999903580813508628) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3178833) (lf 990896382632509476) (lf 1220741)) (node (lf 7046766631) (lf 1135032458745249820) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 963872581281824826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 124809469362224) (lf 892971) (lf 892971))) (node (node (lf 2080514063) (lf 3539325) (lf 1044957171152650288) (lf 2080514063)) (node (lf 3288686607) (lf 94565516623916) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 1144026463994773580) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 140753059471464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517438318590189256710) (lf 7516930055) (lf 1153035867104346182) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 7527109350565335220276) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308436063486623812) (lf 126450683084890) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529086) (lf 7969786151448175050766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095695) (lf 117653515976732) (lf 12819095695) (lf 12819095695)) (node (lf 69823216705567) (lf 1135019264605519926) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 1022408384810631188) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178789) (lf 1153012774138593302) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3490139) (lf 120958896881702) (lf 598041)) (node (lf 15637881001) (lf 954849988058726430) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 8486529196882861523002) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 108864268427334) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 112159246352412) (lf 891817192441036862) (lf 5435957261)) (node (lf 401449) (lf 8412634126500250615852) (lf 401449) (lf 401449)) (node (lf 122609439695047) (lf 1026933971449806926) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859795) (lf 846773496364531724) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 138546787516423) (lf 17181688028) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 9371864822732938641460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 990910679573217428) (lf 1135033558256894048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3195139) (lf 1153035863346249742) (lf 3195139) (lf 3195139))) (node (node (lf 10604445840) (lf 1135009369000722460) (lf 10604445840) (lf 10604445840)) (node (lf 4765294659) (lf 1026938369496236086) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 124809334931478) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 1153035863883120662) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3424615) (lf 846777896827027504) (lf 1138699)) (node (lf 26941055131685) (lf 927828391100006430) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 927853680941187148) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 972881979761164350) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422773267) (lf 86865042718725) (lf 140751985410136) (lf 3422773267)) (node (lf 3691405347) (lf 963864884700430380) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192783) (lf 1026937269984641108) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248887001) (lf 990899679556829196) (lf 17248887001) (lf 17248887001))) (node (node (lf 50029725442059) (lf 1144001175226662940) (lf 50029725442059) (lf 50029725442059)) (node (lf 105015911276699) (lf 1135006070466101300) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 1022398488668962828) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 846773496901402644) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 1026933971449659420) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 125351842578486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1044961022799544484) (lf 1022424878559035428) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 1153022670011826202) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1153049058291286042) (lf 1204363)) (node (lf 6912663591) (lf 6443188252) (lf 6912663591) (lf 6912663591)) (node (lf 98531217821735768226848774) (lf 927843783860142138) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 103365904982064) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 7969876242132420296752) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 810742496966901804) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 1144026463994593356) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 124809469624400) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 102262098051079) (lf 140752253861950) (lf 117110136283283)) (node (lf 99517816152213) (lf 1135001672419770412) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 1035945568885276758) (lf 6107586627) (lf 6107586627)) (node (lf 208915598884972) (lf 6125012664882062114830) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 17044242358287) (lf 963869282075574300) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 1026922976333217846) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1022418280012775438) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 990906277163565076) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3424597) (lf 1044956070835716132) (lf 188423)) (node (lf 3825606697) (lf 1144040757645852700) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9298122885732774887482) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 124807187726392) (lf 811083) (lf 811083))) (node (node (lf 113810124972175) (lf 3441023) (lf 972880885953790008) (lf 113810124972175)) (node (lf 2886000655) (lf 7600896322462261133356) (lf 2886000655) (lf 2886000655)) (node (lf 12322920481182758551622) (lf 954876378217087054) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 990869992742436876) (lf 958547) (lf 958547))) (node (node (lf 118208171532435) (lf 7516979205) (lf 140752253927494) (lf 118208171532435)) (node (lf 30239992635415) (lf 837768492777685044) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308436063486509076) (lf 125351842578522) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141304358887647) (lf 846777894545326094) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218076311) (lf 126450682740764) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866527) (lf 1026933971449659446) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699514015) (lf 1022424877485293588) (lf 140202699514015) (lf 140202699514015)) (node (lf 3309861) (lf 1153018271696814102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3408225) (lf 7969849215037097885734) (lf 1253511)) (node (lf 3959791659) (lf 1026907583170396190) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1035930176393625658) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 138003206340696) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 116553869918213) (lf 122058542907454) (lf 11879456911)) (node (lf 7583703085) (lf 927836087681400876) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 1144027563506270286) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566565) (lf 846777894411108364) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 86865042718748) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9371873829932193398836) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1144052852273938528) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 140752387686414) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 963882476215304220) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 6443188278) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 103364428587034) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506485) (lf 846766900234190874) (lf 3506485) (lf 3506485)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 855787295105073200) (lf 5033271307)) (node (lf 11068262641749675245580) (lf 9371900839435329765406) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 954875277229064268) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1022425980218163268) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 1035922479140667397) (lf 127558248530024) (lf 14161191059)) (node (lf 12148170899) (lf 94564443177004) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1144030862041104468) (lf 62128917192721) (lf 62128917192721)) (node (lf 17181769944) (lf 1153035863212032012) (lf 17181769944) (lf 17181769944))) (node (node (lf 50031738707979) (lf 918828887084204060) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 1135006070466150452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962176150) (lf 1022413881831981068) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326221) (lf 846777894947979284) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 1144027563506122780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377182403) (lf 1135033558256894006) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1044959919126413348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 122058408411162) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286731) (lf 3547567) (lf 1153025968546758682) (lf 286731)) (node (lf 99517413531813) (lf 1035944469373550620) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 7600977394952135344186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 124807187578918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3375473) (lf 120958896963632) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 1144001175227154462) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 9371900864724097204300) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1044959921273897028) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 125351036895239) (lf 990900782423916606) (lf 14161240211)) (node (lf 31339638464533) (lf 1144008871808548908) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912791199944) (lf 1144030862041153620) (lf 114912791199944) (lf 114912791199944)) (node (lf 1024123) (lf 140752253452300) (lf 1024123) (lf 1024123))) (node (node (lf 102815008776331) (lf 94564442800156) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021037) (lf 9298194940028278063156) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287348821) (lf 1022425976460066828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 936852086518841364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3490125) (lf 855787294299766820) (lf 1597603)) (node (lf 1035920284480454790) (lf 139646433181724) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 9371873833230728282170) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 1022421580829409328) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 3219847) (lf 990906279042613296) (lf 112711552868493)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 1144026463994642508) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 1044959922616074328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 116557293027412) (lf 7969930296323065118788) (lf 954862087049461892)) (node (lf 846777897163571364) (lf 98962086740020) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134467) (lf 9371972927815693402198) (lf 14430134467) (lf 14430134467)) (node (lf 139104127525053) (lf 1153011674090078222) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10671579287) (lf 98963563118620) (lf 10671579287) (lf 10671579287)) (node (lf 516127) (lf 927853678659469366) (lf 516127) (lf 516127)) (node (lf 12765696388194831515674) (lf 1022425976594284558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 1044956069761974292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3277145) (lf 990888686185218086) (lf 1368199)) (node (lf 12416524455) (lf 774706003769131038) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1135009369000984634) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 124809469427768) (lf 1958125) (lf 1958125))) (node (node (lf 927828394321764486) (lf 86863432089605) (lf 990896383974686776) (lf 927828394321764486)) (node (lf 11142328842870677880846) (lf 837764096207568940) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 114912858300559) (lf 9298122896727891165262) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 126451354222597) (lf 122060556337232) (lf 963857191810515078)) (node (lf 1515577) (lf 7600977391653600460852) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 138546787516506) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153061709118554302) (lf 140750105985038) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 122608365592727) (lf 927843783054671900) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926021652528) (lf 116554273030198) (lf 175926021652528) (lf 175926021652528)) (node (lf 23623114840) (lf 1044959918052671508) (lf 23623114840) (lf 23623114840)) (node (lf 3391789) (lf 120958896750614) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3375461) (lf 990906278371524646) (lf 1253521)) (node (lf 11611234467) (lf 837756398552432670) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 9372080998813587701818) (lf 5167996995) (lf 5167996995)) (node (lf 7584194661) (lf 127555966140515) (lf 7584194661) (lf 7584194661))) (node (node (lf 1450129) (lf 126450682527749) (lf 140750643232836) (lf 1450129)) (node (lf 11879645328) (lf 954857685043019820) (lf 11879645328) (lf 11879645328)) (node (lf 8781587041621250719886) (lf 1144027563506401358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852433461) (lf 120958896668684) (lf 7852433461) (lf 7852433461))) (node (node (lf 1777817) (lf 963857187447488540) (lf 1777817) (lf 1777817)) (node (lf 11585104749883086422042) (lf 963869282344288308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12618104419007622332438) (lf 1144039658134306916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 846766899831537684) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 112157702848540) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 139646433181750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 124809334964250) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473719) (lf 6789194537325686030362) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 990906277566218266) (lf 548899)) (node (lf 8412490009117514285188) (lf 117653784674332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8412634134196832010298) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 1022425978204897318) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13624369291) (lf 3482023) (lf 7305766433879904206896) (lf 13624369291)) (node (lf 103915460059301) (lf 1134993975838244894) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 963882477960216652) (lf 121509793849541) (lf 121509793849541)) (node (lf 925807) (lf 124809335324742) (lf 925807) (lf 925807))) (node (node (lf 29139004497941) (lf 139646903238710) (lf 990906279982137406) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 1144008871808598060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 114912791167120) (lf 9371981933915436531796) (lf 114912791167120) (lf 114912791167120)) (node (lf 2072827) (lf 6493920524759159963662) (lf 2072827) (lf 2072827))) (node (node (lf 102264984453258) (lf 1135001672419213340) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198964) (lf 9372080995515052818484) (lf 138551150198964) (lf 138551150198964)) (node (lf 103971162662587912732344344) (lf 124809469067276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277077) (lf 140750106034196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3440975) (lf 1044938478649671716) (lf 303109)) (node (lf 2751782949) (lf 138546787385372) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 8486457139288823463994) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1022431476434206768) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3441021) (lf 1153040263674527792) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 954857684640120876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 9298194953222417596492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992432) (lf 17181925596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47832446984211) (lf 1035945568885194757) (lf 122060556238916) (lf 47832446984211)) (node (lf 846777897163456660) (lf 98963563135028) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48933972369429) (lf 1144031961552912470) (lf 48933972369429) (lf 48933972369429)) (node (lf 1139548160517701820) (lf 846773496498749454) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671546511) (lf 112155286749212) (lf 10671546511) (lf 10671546511)) (node (lf 34638576148511) (lf 1026932871938015286) (lf 34638576148511) (lf 34638576148511)) (node (lf 16913244372) (lf 1044959917650018318) (lf 16913244372) (lf 16913244372)) (node (lf 3490077) (lf 990876590483390486) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335889) (lf 3391835) (lf 7674674288259443916838) (lf 335889)) (node (lf 15637749925) (lf 9371756724247253647390) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 102262098362426) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 107764756799556) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 98959536390151) (lf 140752253812792) (lf 3288473615)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 131406606508239) (lf 113257214591054) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056419) (lf 1153011673955860492) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 1144040758115811430) (lf 140752254074968) (lf 5972893719)) (node (lf 3825655833) (lf 918833286473154612) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 1135032458745249888) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249067261) (lf 1153025967741452302) (lf 17249067261) (lf 17249067261))) (node (node (lf 10604445840) (lf 102261024309276) (lf 10604445840) (lf 10604445840)) (node (lf 175926021652528) (lf 1144030862041055286) (lf 175926021652528) (lf 175926021652528)) (node (lf 811075) (lf 1022421579084578838) (lf 811075) (lf 811075)) (node (lf 3359023) (lf 999903580947726358) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3539301) (lf 140752253665318) (lf 1646745)) (node (lf 12550758539) (lf 7896125284738862252062) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 927853679867445324) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 17181925564) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 139646432673797) (lf 140751448539216) (lf 1543675923)) (node (lf 3959857203) (lf 954857686519414828) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 963886876006727764) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 990896381021896716) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859676187) (lf 1035914782559158300) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648939) (lf 9371909858729212428340) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610110881991) (lf 1144052852273938544) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7010510426915794632724) (lf 3260681) (lf 3260681))) (node (node (lf 55528894275619) (lf 963883575726948380) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 138546787385398) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1022413883442593828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 1153018271965249562) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1044956070164627482) (lf 1138823)) (node (lf 1368103) (lf 117655261069340) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9371864826031473524794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 140752723427366) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 24740957921293) (lf 3391859) (lf 999903582692556848) (lf 24740957921293)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1035940071327088716) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 120960238510160) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 102261024309255) (lf 990910678028714046) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 1035922479812231212) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 117654187360342) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756268) (lf 846759202847375374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279038238836817932) (lf 918833285130780700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 963872580610506806) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 1022401787338113038) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 1153025968144105492) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3244369) (lf 1153030367264423972) (lf 1351813)) (node (lf 3288670245) (lf 1144039658134208540) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 8412679170193105797178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 140749300326448) (lf 909411) (lf 909411))) (node (node (lf 43432789811215) (lf 3359103) (lf 140752387964976) (lf 43432789811215)) (node (lf 4228259879) (lf 1135001672419295276) (lf 4228259879) (lf 4228259879)) (node (lf 44535523139655) (lf 9372081008709192351820) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312604388730732592) (lf 6124958620587021942796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546404981246148614) (lf 139646433181701) (lf 990910678565584966) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 7600896326860307644468) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544182333624451366932) (lf 7516979290) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884832141374) (lf 990888684574605326) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14966579343) (lf 6040240156) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 1144026463994478646) (lf 8523341879) (lf 8523341879)) (node (lf 140202699579599) (lf 792714904921833492) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195173) (lf 846773497035620374) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3539291) (lf 122058408509478) (lf 598057)) (node (lf 8560118009301034123428) (lf 963857187447685150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399365) (lf 1026922977138868282) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 114361826566224) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 113254932381701) (lf 936853188714823742) (lf 5436219409)) (node (lf 7583703081) (lf 918828889500385324) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1035941170838765646) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 7010555458514021908492) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 138547525812336) (lf 140753059414120) (lf 10268893333)) (node (lf 12416622761) (lf 927840485727911988) (lf 12416622761) (lf 12416622761)) (node (lf 972894631594852500) (lf 1144040757645852768) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 1153040261392826382) (lf 3227907) (lf 3227907))) (node (node (lf 1245328) (lf 1144016568389681180) (lf 1245328) (lf 1245328)) (node (lf 5033730115) (lf 1035945568885194806) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 124809469149206) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 140752253534230) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3457383) (lf 7010591507102250238000) (lf 1006739467)) (node (lf 24741897609229) (lf 954849988461625374) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 9298086866831360507980) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 124809335259198) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 86865042718727) (lf 14899970236) (lf 10134659219)) (node (lf 3691405331) (lf 8412679162496524402732) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412305) (lf 1035944469373599828) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248886969) (lf 990900779068473356) (lf 17248886969) (lf 17248886969))) (node (node (lf 50031738724379) (lf 810742494416699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 1144013269855060020) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 1022401787203895308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 7010555462912068419604) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1035941170838618140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 1135032458745249846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1062975421309026468) (lf 1022435873675477028) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 855787293628678170) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 7674593222366639472676) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 125351037190172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 927843784262795322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 124807187660848) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000833945388945089052676) (lf 3539315) (lf 990899681972748336) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 810742497369554988) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1026932871938179148) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1044959922079203408) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136316053) (lf 102263641997370) (lf 1044957172092174398) (lf 117110136316053)) (node (lf 103916265447589) (lf 1144008871808729132) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 117655261151318) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 6493947546356924235790) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696870935) (lf 98962086723612) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 1035930175722176566) (lf 8523341883) (lf 8523341883)) (node (lf 977398781112287384) (lf 103363623280654) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326231) (lf 1153035863748902932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3490133) (lf 140752387866660) (lf 319495)) (node (lf 7046832169) (lf 138546787516444) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 9371909862027747311674) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 138001327259704) (lf 811051) (lf 811051))) (node (node (lf 113810124955787) (lf 3473791) (lf 120958897029176) (lf 113810124955787)) (node (lf 4228210703) (lf 837764094731173932) (lf 4228210703) (lf 4228210703)) (node (lf 12322920481182758551566) (lf 9371900865823608832078) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515))) (node (node (lf 711652314142883974) (lf 7516979207) (lf 140752388145222) (lf 711652314142883974)) (node (lf 34638307581975) (lf 837768493180338228) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237843) (lf 1135032458745249882) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304358887615) (lf 855787292823371790) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014032031887) (lf 7516635164) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819316894) (lf 1035941170838618166) (lf 12819316894) (lf 12819316894)) (node (lf 139652943757518) (lf 1022425976996937748) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326245) (lf 846777895082197014) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3440993) (lf 990896382766727206) (lf 1384583)) (node (lf 352291) (lf 1035914782559354910) (lf 352291) (lf 352291)) (node (lf 15638077641) (lf 9298194943326812946490) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 14765490275) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 116553869918215) (lf 1044939579771912254) (lf 14026940559)) (node (lf 97318323159184) (lf 8412643133699505373228) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 1026933972255146062) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566549) (lf 990893082486964236) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253525) (lf 837756396002066460) (lf 1253525) (lf 1253525)) (node (lf 32439015923739) (lf 954862083089530932) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106488855) (lf 1035953266137808996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 1153049057485979662) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 112156226453532) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 125351037190198) (lf 14161584323) (lf 14161584323)) (node (lf 64328477483045) (lf 1022424877887946778) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522869) (lf 990882088310046746) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1812062219) (lf 3359083) (lf 882808892869345328) (lf 1812062219)) (node (lf 11068532859376786292772) (lf 963857188119035934) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 8412670172889455689804) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1022431477776384068) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 1035926877187244037) (lf 17181687996) (lf 10403111059)) (node (lf 12550824099) (lf 1026915279752085548) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1026937269984690260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181769912) (lf 990910674673270796) (lf 17181769912) (lf 17181769912))) (node (node (lf 85231410240267290920763402) (lf 927836086473162780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 1144013269855109172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 972895731106496662) (lf 1022418279878557708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162383) (lf 990893083023835156) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 963886874261880860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111747322053) (lf 1144040757645852726) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 140752723410980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 140750106083354) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p40204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73a942c85d0b914a0e34b8738a3471c4c8d152818e0e19dc168871d24ff0f3493ec8ab115a1ff2431c6ed0e6d1d8e3b18862a4f71a2c9355279909a1d9c93bc85b0b9149d62d89154a4bf19dc92f8732a4e7148c292802885cb1c4c1de874c85c30b9403482e0a4e302cc274526f910e1aca936c69924d71c2437683b70e6949a645188bca4cf11e423b8028a4cb1c2437486910e6918062e68600a4c7175434f842d0c214986238923aa4bf48b438e525d8492090c2f942258baa1764112487f8ece21fc32248818c8a0b1444088ad0fa1496e3b18854a4b319d438bc70924aa1c5c92bc8a90ece213445b919ea4ab11ac34b87090d721af4399850d0b41494e456884ea4a311d42398028a49f1ccc286c50d109d0f9636d808f07ca041c014524d870e1a0c155524b85ba1aba924d2291179491e2eb85d9005149163758732a48722c4412c88f10494906357923f915622b4444523da2c2221a91dc68523c948e62348709246f22ec3ae884f116e1d9c45487170d7a168291ac68b24671c2439a523185ba1aca917c5d30cf617ca916d20d116d4896384825b244948ae3e99229914621d28b6c25b05a60b123ead16d0c891d8620a86008ebf173434386550e6a22dc45e88bf0ece1d7c3b0888710ea1f5430082c50596103c31a80b309ca13bc359522781c60b9a912c3a905a2482639d92090589488e32288532443223c44149498e1609841d9817712921cea90fc70b0b421af438d521d85e60d8290dc6350c861acc15a84bea433190c25f52178a2a1582399c7090e6548562d084872427213445c881ea423098416d82c4a41f2134906c8b91151482e44787d4a4131f5444788be8447011c1115207806647fc090476f910a1dba902c3db0861181602386050449480e01b824303be0842900c0e703ad02a6019829b015147fe07e80fb0db547f617c8378a3f71b642bd51f98ad21b6a8fbc03502c201ca8fac60708aa476a8f9c5d50c12198a8f8c1df041d47be02483e108e210ba8f6c5d30bae101a8f5c24504860aaa8f4c67d0c59479e26a83e1085d479638982690cc5478e34f91e188e2198a8edc04723b5477e07c8120a3bb03e40b08120a3b7089c0138432a3b31144264850ea3af1d041e151d58092115403951d38c4608428e8c5d5239f1c4436d51cd8542470a8e5c32d06b5472607c83230241471e8e180ab0d0a0aaa8e2c0e10399470e01980a88f6f229c3db51bf848646fa8e0c16503a946fe02381df044d205e45288168e3f1d9c454871ea37b1c1c3f687f50ece1d8c45488550b46169435e91bb8c661c7a8dcc26905620aac1bf808501c602aa8d9c1f5236546de387867b0e5546d622f80728c6318c438f88a90ece1fb444a83610c7e1b32318c6310c6a1b341b0889911461fc28d9c3ef0dc6026c2e585e910d61d7c3e4882322fe190c24451b180ce167a8d7c40f0a2a161c2b046658cca350a8d6c8b90fd946ae8cb85c4a31722e442d450d8eba22ea283c50700d614328c4c4270051461e8698ee30902435a6b5c1ad21b9199651c8d6b230e1d9c3fd88a90cca05ac0bb8c5d23120ea4389915f23562c5c1348380a3131c4c38483972356457c58b826906fe0e1c8c5515f85a20f32332cd6b0cca457c62e47ef8e121fbc3fa875d0ec622ec42a87330c7216928bfc67922fd457e384839f0d32098439c8949a30a0d92332cd6b230e1d9c45489490cca35a24a4cd6b1472461c3b3886710b61fec3d389490b8e16148d5915f070e0e143928193032a2c5c5c2810b0226026c6868cad0ab60fa42018d5f22f3172c372867322f1457e389870922be0e5c8c488bb0eba213c2d185a50a2e11a46868cad0b521a0439751ab85f22e145fd83a522fb0d241e549498e2628e48c387670f4e25241c38385032a2c5c5c2809b22fa46ac65649498e56252439651ab8d021ca28c3c8b7230e45ca8d4c2f90659469e2c385c4a34b174c2f851a386fa193c39751a18f3222843c1519f8e121a5c23587330d8616828cec8c3100b0f343b2c7651009466e22c86fca33305e41b45197a2c2216a4a4ca3912921a043418721195a2c5c04d8eeb01c202c20d2c1310349465638e863506c1464e1fd80288ccb1c248b18b170e361c7437086dd0dbe199433a8b851abe343465691918416463e2e984030bed463637086770e31462e6b4871b0e3a1b8433b8b8507062c5a8c4c7090e6e461e3768bfaa2ef0d8c35f9176a3031c240b691810ece22a438d86b90d7e1cdc1b191859176460e45687eea3031c243f688b706c61b1439b517f81360a128bec193032a044c04d8d0d0b5232b28bdc2ef06c145e60fa85e8a2ef0d9431a8718a2eb1c24426884f0ece1d7445488bb0e2e18bc39951738e121a64399517182f209842d186cb06d145be3bf88a51069457e389915f06f145b64568880a2d71c2c28b85a0a2d31c2c0bc8364a2cf0b4434c83a907921cd48b2c7fb22c322e445b515f8e260dec0b58269162e195c385915f1ad219dc8b188a90ece21342d291610b45458e33b871ca2c311ac67086390e16146435e86c31a521c5c4548767116e1ccc6b585b70e99457e389837b02d6193c385915f0b4a168c2348517195a34342d4872ea2bf09a458b884d0ece1fec16883cd07422fea0e9c09b032907460e8806703a5457623284150979456e033806d05d1) (ReplayFast.packedGroup 6 0x1ec640387b0907f219441f482790ca209a3d7c8650f5d21f6447888290d7223c44643d991460f623ecc8a30fb120f6451883c902b228c43547f98ff22052425c7f9109520e63fc8838903b1fe440e485990b221f23e1c8590f851ef642c87bc8eab229c3aa480d914e20323d1c8a70f451d4e45287528d9b227c3664809913a1b323b9c89b0d991dc644a86cc87b320241ec40598ee601623b5c77100b11da63b580588eb31da402c40118eb200423adc75b00211d5e3ab80108eab1d54008535f87de19c4371848901260ac40f685e88fef1fdc40388c324654d761da817906c61b2c38483650c861b1431d9233109f22ec456884f0b4d4a0e384928286c31c341b043698e1a0da21b1c70d06c50d9e38683668e3b1c1c38e45a58e1616922d0c70b0b41168e38585a28b4f1c2c2d345e58b9617922f3c5cb0bcd17a62e585e8a36719e48d944c38092130a972c04525c918161228604a6b7090c11140a981c602a292ec5d324b948160249204a49b09a492653598d2e49128fec71323f9479e02491e6a3e3090c8f851dd806a47728fac24923e9477e01a91dea6af02148e64227808e089a115c047045510ce0248432886f012421b4431809210c2217c049085d10d602484348e931c443a447478e221d1a3a5c7110e951d1638887448e9b1c443a64229808e08a2107c037041d0e0638983808e5b1c3c39640af806602ba055c033015507ae2ec81ea87cf175c1f34127806a049a091c0350245048601a8120818b010c06240c980860322308c5d50c2105060228140828701140a14147808a051a0a2c0450289031e02180c68183010c06040c38086030a056c033015902c601980b0824b00d4092413f808a04fa094c035025117ce2e985f28beb174c2fa460f8baa183a306c5d50c19182e2ea860a841b00dc1064215806e0852108c0370421084e01b8212880f00e4203440580721012205c0390815102601c8408881b00e420643798e260de21bdc71306f50df6389837c86ff1c4c1bf518d8e0e46322fbc5d30bed1cbe387872e8e571c3c39547298e1e1ca29a2c707268908960238224a3db00e48f6516982f246f48b447538ea600429aac059022a1e2c3b5535385b60b4458e53518866175c1f186daa69f1b6c0849348a69b196c137826d0db64d2e293852900514d2632d86590122491a9a3d04120ea0cdc7db44c5898a1422261c4c307c210c29a2c70b0e1a311a9a1c67303ea09fa99bd337009216029a0c5d90cb608441564d618b9617346b0533f88ca13c425f533d8b3a1c02695c6e90dd634aa99dcf4f0572418a2f8d19b0be14ce62ca8700a66f16042be83e308614cd623c80bf01214cce0b381d6a66316642bf532f8dfa1bfc0b4835aa65b151436d532b88e213a2994c5990b014c9e7a6911109764422992c01700320622954c59b0df91c7e383871ea41b173434a86f1241922ae95488aaa41b08742ff47ed8e0e48323b3c7670fd94c8e91582c4a6431b7433787198e0e1c623edc7db0f97223c3e5531fa0623e3c18390c2a63b11ac8b5531b8de618c298cd16507954c5e13092b28e371c1c38d517b84c245ea98ac28b0cc54c4e28c85a2a41b1c6445bd20d116d4c4698890de9063223c41853118bc2434a38fc71f0fd94c3e45a876507914c362b586daa6170194984c06303ad4c1e18186daa60b0974959530390d6228c3e452f985a24be2980c2ed06920d0297fd20b0fe51f3e45c87cea5fb07d46f952fba35a1fea97cc25b0589213642688b910b6171297bd213090521d643a88a3105d4bd62ca857a90db223c43652f38d2217f23b6c8a10eda0162967d2cf00b14bc636e866f0b960cac0f685e50e324bbe43588a3115d4bb696f92dd0e014bae4218795914a1e52974c87710a54b760b292dc912f22b444b86cc9247157c491478b914e1e2a973c0ef02694b960ae813ea5c70d0c45e87e591461f92970c6e51133228c44c86cc8eff22943bf4777914e1dda96fc16725bb039c03952db81d201ca96cc8770fb54b5e0b292d581d2075a967d2cf0ed94b4e07392d182ca075a967c8a1106d1ee645087b8a59b037c03952cba2ca0f2242ac16900e51cee2ca85ae831b1bac28c85a310aa21943fa88c106ca18ec39d418b831a00740c549498d321bac4a452c9829a05542b151bba2d61b7c8dd52c786020bfc92851998e160bcc0bc91990b464b163fb880710ad4b0e388869d0e8d4b0638683b110c5462e8c5884c8e731c2c1cf8738a57f039c0ea484191462102419c86510654af60758072a443201c3fb4877911e21da322c64524421fca90ec70d0762487295dc2d105914ae638682f3075e0d8245bc8b70fda1cd638487350d8a0d8295bc85d0b8d4ad68d688a8a5671c341cc921ca2e31c341ce9170a56314642d052af8e1a05e42d252ad835a0742955c66d24614aa6456885ca54f22a4415c8b910551d862e68760a54b1ba43488732a54710542fe52a18c2a1aba94fc47109514a7622d80728f4322943d0476f8ede01623f5c8590fd51d9e3b387c4a537487c39952998d161cca441c8830c894a5e38386eb0e6d1d763ae88aaa52b13cc359521f8e1622dc45d87670eba22a4427921f0c661c7291bc70b08d219d491b5293880612a2934d26910814a4636c8554a51f0d1c1e8528d91722132945c7090e714a26035928780de)) (q (ReplayFast.packedGroup 6 0x53461778362a99f019c17354cd88d21222a65c1130a7553063b794c0a9934a343d354c796f635340fa8b0aa98b4ddc2d654c382621bcca5a54c1908e164242fc85f0b8d52fe9a68378a97b1a0c1c3872aa977085c16554b98cea1c72a5bc3a7250152d61a482ed068552ce1d3825b28ad52c6105832a917305e41ce88b8a95f308c2788c12a95b0efc3a354ab8d061caaa54c58527cd529e0f683e90bed52960cd81d0a38f1a648e354a38d3e10b430554a182262902a4fc1f50dca1792a4ec3b910c5526e1dd94998d324a2aa4bc6df0e3552560bc8366a92707d418554678cea519aa48c66f0cee2c42a47c16f291b145c2d1548b87de17a2a44c20b0659521e5a884f116b1521617c934d23f9520e235869b098152061b886daa8ff11a4957547d8e3248b439b547b8562128c2fb544782ee511aa3cd34d06fd4fde238869f27ed51de33e91a4a8eb18f42d054738cea328a0c6c177031951c63708718a89b0bcca26546f8cee09fa694c6f10de634a2a36c157027d51ae10585f2a8d3087416254678cee2b5aa32d2492419518e2e686f11131518617c837aa4371a6c90d545f84de0df2a2ec6130c19516e1d782f302f20da432192aea8b31b8438d545781721a6c16454558ee222a2a29c76d0f05514610e9062a89f4b142d2544d85da2d0aa25c661055d51261798362a88f46f41b1544582ba0512a21c0e1095951061238228a87f01a403681cea87b184c2f9543b8c8e1d1aa1cc06b080d0f9639f83e523c950de32185a6a86b14842aa543380ce1442a18c16d06c550be17c8328a85b0a8c331542b82b204faa14c78b0ed1509e105867f0bed509633e8408a8471b7c9c1920f240d50861c2872ea83f0bbc1b3541d84ba0d92a0dc5150a69506637585870e6e465e8cb85c6a3030ed48c0541784d20de2a0ac2f90db5504e36f858728231c6ca07c8ab0b8d4b3e9678500a81b10b42bf540b8dba1c62a04d3690cea501e92d88b30e39501613491fca80709b4a00c26f24e54ffe04391c2a7fb080415553e98a2e4fa29fdc16500e54fe645987af03294fde21684e2a7eb188c9c053f387be10129f8c69d0e8945d68ba85a10c6618e49f7c719245a1cca9f6c6e711314fa636f916722ea168445d93e8a7d745842d093e98c721cca9f3c6130df94f9600f8302a7c7184c207860aa7c3188c9ee53dfa4b6168a9eec60b0c1e191c9e9d25d27a6088a9edd22d0e314f660f1820ca7af044c29d871927ab20fc45953d383be17ca9e8c3db085d4dc69c184f126e222ca9e7c719279b4ad41b153cb8d3a114c230860aa79314842a953c78c4a182a9e2c24904454f0e0b0835aa783079c11153bfa3fe0c5c09053bda4a616829ddc6df27054ee61f887f900b14ede45d925326394ed633d8728a76701ac0ea45f18c5217c2200c67d080246929d8c8971175202692d8808a75f19ec8d253ad87de4b72045c08b01814eae37f84610e014ea637e93a784aa18b29d2c587256d4e8e32b837ca6ff4dfc2d053a184a20d6a2b0c561108221429cfc2350ed94e760b08120878f0b441e3539b811603229ccd1ff024148e63389238a5bb4b74903539784160c9a88ccfd10abe44629cac6770e314ade95b9167a4a61d748b353938eaa1e029c8c137271f1e543ac538d8b321c02949c67d25254e2e04580c2a713161438253878b0e171a9c2c5ad0e514e0e33a8718a70319f420191a4a6ff483c38d48a189e222829bed20f0e314dee95a8364a6f320c442953778d021caa9bac6810b521ca29b9c0e9039d4dc63b185c4a6df23049b6c7630b914dae074850ea6d314649b3c4690b414d962d48408a6c7036c0635361a63a4d06946931390b6171a979c2530c594bc60898bcaa5cf11ac2d052dd8a6a20f442852b182de4a8e23485a4a4bf16042bd8529027d48e61f785e2a44b1a843a2482f905e21042b0521b84b621f2272c65509c948561ed8432a4131f54439520788d245aa3afc7090ebd475e0e191d6a3a71c1c97851c98d36486a8e3c709241146ee3859214a3731c1c92f5199849a474a8cac713237118c63838630a2f71c1c8ca516984ba45a28bbc5d3268145b61d79198831b1c340c651678e0e46ea8b1c15f240d457601991c691731c1c8bb48ad8e12459a2f8c5d30be1229e37792a2914b1a6491248a38cd248e2450c69322b9131624584c4913f1c348bd489d807a4b9a44dc5cd25e5225612892dc911f1c24989488d8e164ac2442c70722c5220e0ad835a90e31a3c8b648638e12218a434c16123910d9638683648bc7172c2f14115805a04522fec5cd0bf907f601781fc83f300bc0fc41fb805e07ea0fbc02f03ed0fce01883f287e300c41f843f580620fd2050c02b01410276015809c813f00ac04f4137807a04da09ac03d026904ce01e8132823300b408c40bb807602ea10fc03f043d046e016811a87ef00c41fb41ff805e07fa08bc02d022d106602084188837010420d44178082105a20fc041083d1076020841c8e6f1c2439b45ff8b9a17fa3e3c8ad0f8d1ea645687a8904322b44104865915a21a23b8c8b90ee1206e45c88708fc322e43f04011910a0042408c88510211eee44287ba8ef722143bd4785910a1e12407c88510351d5e4508756900f2284407479991421e623c6c8a10f191fa640387e88fbf201c3ef47cd900e1f323d9c8070f65) (q (ReplayFast.packedGroup 6 0x584094567788ae039424c8510aceb174c2ea8d0b1a26185468756719176460c1b15309a61245dcb3881d72ce759743815663873e598ab38d17726655996515861514594c26b328165261159be1268210acdb12740728510acd71b942f0830aacd3174c2ea93a6accf174c2ea862c9baf3a44752855f1bad59968bb92d0acc70e945cd566182de3102b2fc25506b559762e985d52cb701bc036862ca2ef01a407380e122ed596603481d6acaf1534a7a565590ae48841b1565388d61692b28c17729a1593e22f80eb0a1d59361cc93052c974bec1e64db3807a36cc78d51db8b22203c4234db39b6636c4020803f1ea23cb48ed86070dfa1bfc2b995a8ac93079c18153898cfe46928edc03f1e5a01047a88db31b624e24113802303ce58fc8ed8142a71301047a8807100da4e247ab8573086600940a15389807e3cb412382492711591e07b8120ac8b58fc18b9338ac870f6c20456419022211ab1fc5770db5476e037806d23b558f61238226ac7703dc0ab8142ac73077c106563785824102b1ac2ff04da0de2b19c611278a182a7eec5f7049e46927b3cfdd1d9a06447b356318d0a0ac2816cee9205a09e4844562f81c603ac256544381d2510ab16c0e1095d022e06d808aac57011402181caac53039c99956278a32169ab12c6ed2465588e2ab84a30aa958861c2872aac3f148436d51758dd614648ba561d8a32586a453c5cd114d586e38c9619a41e4b9ab0bc1d12c2b1a842de82e4ac274e5491f95f2ac230bb43798770ac1f16ec0e8560d89ea19a49b6c71926da22cab05c3bd03a158260118222ac0f103c27784e2ac0b056c0a25603903622a2b00c42d0af557fe27786130d5957f62d4872ea3c717548f155fb8c2a1a24af955f985fa47fc19655f7a46618ec1b055f585ba09faaf9c66d249557c617090b086bf18fc1af8896abdf21fc3e2477390fa1dca9f9d3f3080a0f6c2bd55ed90da214a8cdc40d08b6466aaf5c24f042957a6345839f2a3d579e3118702a80f501c97355e5a41e168aaf1c5bd03a157861a385850e01577e97d83c8a94f20943e58483294e09faaeec8271121576e16e83c8abb31a2c33584f90d59575e12e8360abab07b413f55d38c264e02a00c6d92b2e50041bf51918d0a4642ae8c3f907cd573e192855aab9b0eacae5d19d2465572617c91a9064e058409155c78bde155aae2c20b0cfe0aaaae1c8651111570622f850e91471a2c4518732ab7f154419755bd8f9a224aaddc67d095212c48d280e50c5618a403955b985660abc100826b005156de334871cab6b48f439955b388061562a35c67f28d552163899484ab631b7c38c48798cca354a3f4c8790fd20d12ad7c62727821842ad6c5070a22037c27641398046007409c9500ab5747fcaca54e3886610bc8f794e2ab53056cad3c1430207040c08086da801b020c06c80c0800b003400284bb0176569620b8787903a1e1aad1c0db03520732ad0c54d2b29567e298959d81de0462acdc6470caa12b2259c6110c5912ae259864d0955566625384930cc5565e17f826d06fd56560af8122ab2719fc2f951e18812101433e91e0ab2300ac06a8758892f17ac24b8406ab1f193c33084aeab1b008c00f818ea53b059406d929cab17117c288558983e60fd2ac3c81d0f3d13ae29883d507e1139627284eaab0b1a743a6558387520e6c1d08ba48efb0fc43fc877cab0303ac288557f81ca143aa67c06d299d55f6abe80e705b642daa93c07f2a4e541aabed33325a21c02abdc2e704a2094c382557984a20b9aabbc455086955d60d58748aae706d427455718d424caaab7c06b03ad55b63238655095d55ae03781d6aad346b43fd83caaacf1aac8ac556580e201a4287556388ba4daa402c8051125558607382e700da075aaafc0e1266555762a6955ba3fe048aa8ac6692a295566220876caaaf03ac287807105cd55568be927d2aa719a4a38555187a21abcaa7c86b1001127e341872e891b123424f8662aa9b08e4017803d029a1dbaaa5c15301de157c09b55498a821b6aaa3c4cd018955162f78408aa87041436d554181de045aa9fc1e3042154f618e8120aa77153c09155398cfa17caa9bc55d0b3d54d607c81228a17037c285553381e2064408b5527aa4e0282a98c4c90af210baa97c085015554b60468188aa570cdc0ed821eaa5301dc05d809f2a4f1ddc3c055258eee027aa91c3db0b05548604180d901851cd68b091ad0e69547e386951d10fa1fcc45f8734aa3b1b04364951ba46654668c28360a3134d2ca80857b027a4622a8bc24b042154569208718aa27499ca715511849a083aa87c2ed06920c2a94ec039253954362f7840caa1749cc2ab47c78f8e0f22a84d2ef0bc51b163628360aa0f01fc05d509d8892110c84e4f69805a00c40178f68aa0b1dac42c8620aa07146428a8cfcaa034d2c2be53d78dc24f5aa7fc6d90af948562279214a9fb0a5c10754fba6de4a2aa7cc3c306f553de38982f906fe196c36d54f582c604a2a79c26906f953c6916871ca9df0c041bf54eda45a1c6aa75c5870226145429c54e981c202c2a73c159028953963c58796a9c71a7c33154e18fb20c32a6fc38505f21cac327837e8f8f1f1c3fe54dd8dce0d2417694db82260c32a61c3a3298553661769462a9af13c464754d58dbe4e52a69c37d0cae1d1aa45c6712915) (ReplayFast.packedGroup 6 0x3b400e8019002a008c01296db2d22421405b907f08b655142f796390a5a49cc108830502321554b11878f092a3b543b780d5210502de2af814b007a00b402780ed003a008c1ea85312ea6567c18282110bb60fd4405880d102e1e5405b8768aea7157c01e804f01da00743c4878f102e1e543b780b7882e5b6406584b5016e5cae0cd972aad235b6cb4880232ea604ac0118623044e1bec9a356db887e10ec842975520fd5a467ba814b007a00b40279691210a1184baa907f07aa5d64bad80590ff25b6c2ed83f50a5a5d760b3859eadb7008cb6d8210aeb7006400a80cb02ce01cabacc461007a013c0768019002a157409b879b0ede032c2cc8072adb70bf47ba96912db64212babd58708355d5601185ef2ea7084417e96db8df60ca2b48c14b01da008c012954b0f2e1e2cb48907f2a8a17bc2968211060a0462b48d54b0f2e1e2c0a596912b3e176c1828210ab8f052c01e804f003a117c22d908320fe5644b6d8ed4809f387c71191ff009e41d41199041045a008cae38226aea3468409956918a620f54aa5969107e9571e027907504724084120908b004608b4ae3862304215d2e0b38032ab8f013c8ccc2fd0651013e8cc8019002a008c00e804f24e608b470f8e2323fe3dd4ba590812e9a41041179021062a1becae38210ae97006400a8023003a013c939972d1f6e042c37d90850abe155c37d90850216006400a8023003a013c939852d00ae014c0768e1f1c4616442aa86db108a04143c58fe92e76045a10cc55f0b21013eb968fb7004a013c8408219060a0bf48cc97511eea0cb4aa2907f2e961bec842575184320bf470f8e2301fa1b6aba5c55f00ae014cacf85312e931e4cba1c84b0b2146660119198ab1306a40064219809e08b40118219211608ec11a9021208208449f082268433013c840972d1f6e015c1168023004a387c71186fb210a157cac485db27c2089c820822f2042551483f83d523fe3dd429883f51016205c3ca841b0432552aac4d72d1f6e08b401180251c3e388c1089021045e410411385f923fe3dd4ba183d500ae157c20d88190f162034ac45199845a4662027c22d0046013c8ccd08b046a5d1a027d72d1f6e015c029822d002a008c0128e1f1c46115437d974d23fe42148208f75045e4084aa2907f0a62013c31191992df60c14acf87890f261dfc425974b0b21013e842972d1f6e015c029804f003a006400a8023004a387c7118431086612d42ae934b0afa164436d84dd10860414797877f2e915d3e37b908cae9b181c113574bae5a3edc02780251c3e388c2ae842f211212d4b6886db1e5e041cba4d6f31fd15d1e1119040ab13015c029959f0a625622ba2c1912e355d0e83f974188b61022b9fc45508655cf6106938904215cee0c88ed52e730384b9bc4a301555cceb998ed4ae6b006400a845725b55cce23d973181c202aab97c0e123855cb670f8e2302055cae0618f2eae5311ec240972781563b52b92c52d0a62101483f572387b6113c202572184564102284c4990a115c7e22c859eae3b0354240809eae3701e404f57198b6e5b9ab8bc43d082d5c5612a8072ad93036c0ea56bb82965b24b5d57138c9a13b2b88c077019a02eab87c4470ed15c36229842eae1703fc0a15709810603640555707849e47523a5c6a10e954576042915caab30104aac570585f247e2b81c015003201ca00bc1e30605004e009801700e50c5618a86daae030f7420356ff912e21cc30056fd80820f549dc56fb862a0842b7cc69f0c19477619091dcadef021c0448662ac7317bc203554588b65512121c2432c715bd625d80ba815b01a403880ad00421012b79c19d2a0d5ade01696b6ade300b40a984492d6d5bbe0d7800caa7703e4a9d56ed80ee120405056eb81b2470a019c03301c201ca263c4c709a6198ab74c43b07aa105c1f8880d10315b9e350874cadcb0e6c44f56e3873e097439a56e18b6e4892b6fc6ed074a0d249659232adbb0e2424f44df87be102a26bc4d709be198ab6dc43900d6202c275847b01555b662af8134adaf03c41838114850f09e4050427d84fa18d414356d5804e0842b69c435086e01ac01080c4ada3137421751b180d646c2b67c01f01815b3612a824d0be54e2e26e938aad9714842ca8556ad93539408b56c7889e13749e851b581d646d2b62c227003e0312b61c031088a1dbab60c3b312bd5ad615582b101c602aab56c5e510ca21cab32d66514515a8602d82e6acf71a0cb3d865b0dae4c24b5096ad06514c2632d96b526115afe12982e6ad7b052cb5dc0ef02655ae64358852ad475a8c74384431d3d5ade3b7878f022d5ad601b803305615ace03c809caa2f174c2ec9516ad6301bcab75365a6ca101ab57c15701ee048ab56d6a702be480415756ab81ce5aa60af81d6ad4f057cb52c0e103ad5a8e22584471cfd5a860b281d701ce0384157569f81060312b3fc4532cfd5a7674c969b8d5638cab4cc15f02515a5e1b181930f5e1fd2b4ac0f9024d591e0ab9646acdf174c2ec966ead270074055569190221e6ab47c6d50baa175c2bf857d099210c2b46c0bd09d15a2ea1b8366ad1305dcb43c5190b4547b62e985d708124dd48f656858ba6175c2a58408a2ef018c8bb56838bf61aac51c568190b21daab3fc5d50bae15bc219567d892a115c203567ba6161a0c1c49308acf3)))) (q (q (ReplayFast.packedGroup 6 0x4d1c0c1973506b6420c18280d526a909ee226802d009e03b4012806b0196038406d95592d6e3b54797877903035c9403b847b013d02de7db803d001e422c0289085089a030c7ba802d009e008c0c090810abe02dc83f827b0196036c07487591e5e420c40b84bb083a17ae2fd9746816f0144842800f211611340618f75005a0f5405b97532042567c182830720ea0ace0b2835a84f709ec84184570566421a233c499015509ee007908b00a242140618f75003a09ec2338ed5099b5cdc8434467801e422c0289085007a1134061804f01da008cac88795026e088c0c1427b807a1134027801d210e5cdc76a84672b2106067db801d030201ac228844f210641fcb94908904f601448428f750a6200f4007908b089a030c016804f00461dbc3b4878f101a567c1fbc3f7060a176c2f082112041119e3ca889d07b3066c0e7427b81aa034476a8f2f036e00320c0c051003a006400a8023030254040c0855d1f6e003c8458051210a11340618f7501da0074a5281350f3e212c2c8853120fe421cb9d83d883033edc13d94a5030109ee012803d001e422c0289085089a030c7ba802d009e1e6c3b7908904ef10bc26496d1210603447974181804a10bc25a8fb7007a003c8458051210a11340618f75005a013c07680230266422426496d121063cbc06887590efe5bcc7f4822320820cfc83e91d721190146061800f21163dd4016804f003200540b380512106112cb968fb7007a0604840908904ee09ec01980731daa032c06d95911e5e1dfc25d96f307b34ab47f4427b82ce4eca13bc19b035a06dc7f48f2f01a201fc25d95590f0602ea0c0d72d1f6e00f4007908b00a2420c22581670b0a030c7ba802d009e03b400c80151c3e388c229803300e63b5406580db2b221dbc3b48f2f0f2a1e843c787770f7601dc0c8819d2a66045404f971d026a0604373851525b90866b5b87790a5a027c23d840481873dd40a596da80a311748cc400f9eea0064028800f02a6030a0c1c15902ca4d1a007c0511eea0094007852d03064214298907f210e116c251840483070064aa1400f80a2006400780c3aa864212007c18320fe0144baa800f1eea013c07680c32de259dc84140c38bda003c2c280c300a1060e7ba85ed001e03b408b85850f1e0144baa804f2d86030eba780cb1eea408400e8019002a008c83a832f060e266c05592732c4501467ba8e1f1c4601440a595c680a33b543c8800f1eea03b400c8015022e060c065805101aa03348418f2f08be4664039908502b20864061908084333edc3c9884b0431030e00e8019002a0094266842f018606dc09c41839daa1e4400780ed1eea045c3c7877b0f121e843ca97550bda4084016804f003a006400a8023004a387470f8e232d6e10e4bac847b2a8e5bc4222843f20fe4204202840724e617ac08186db1f6e04147f4974d00f2410404e81db04f609dc00884670906529c41187f307b2146c28e8135026e4ae40c155479eea003c76a87912eb211ecbaa80ed009e5adc21c8025210a551c83f84050a96421aaa3c4390886551abacc0ed022e1e3c3bd8e1f1c46027c03c87ba8f235d5400785ed20423dd4016804f01da0064012852d0f2242140a9853120fe421c22d840508f6125484180d508921dbc3b4878f0eee045404f830700ee41d494e8f2e8f23003c2f690211eea387c71187912b8f040c7db479188c2013c07680230256052c37d9075060e04543c787910fd60d54bad93472e9a55348cc9081087a420a007cf751c3e388c00795c71daa06443dd55c7803a006407080ab2a864214298907f0946421aaa1c4612e95003e7ba95c70bda408470f8e23001e1eee7f48107820e550a159c4950a210aa6154864f0565003eb958fb70296013c00e801903223b54843803301c2470c055849d2e76059c0b2827308f6420c83f908520ea4274183959f0f1e1eec40881f7001e0fc2b95c01901fe3fa40c88ed502b200caae3c06b0872115422f846108b64204841908520fe054cae397591f6d571e230908502a6116c83f845521020f5422f9083087201ac076801d0abe571c40b87952e2e5b6425a84bb2e555d66016804f003a03fc7f481911daa5bbc0558f2f08f60344b7e57558046010401f90812e9a41022f6c5ed2db75cb47db56919c3e388c36d45ed9c3e388cb48908108aa5b6c83f85ed088a110c8429547a10646660b380e92e0517b67118e1f2d224204b6d907f08aa3dd40a5803d005a013c00c80230bda551c03380cb0eda1de437d803301d2036c76a90831e5e5bb413991990419551e00a816723a917b67118e1f2d224204b6d907f08aa3dd401190852eaa176cbac820d2ec217b42ed853108aa052c01e802d009e00740128e1f1c465d8c1fb880d108a1da4aa382910156538c2ae8590aa8f3b5406a80cd2106551c7975763803a11ec0558ed50902562c84157618a62052c01e802d009e006406580590ff20fdc033803301d23b54bafc48121055d667ba8e231c3e5a4484096db20fe052c01e802d009e005418282fd2b3e0ca43c7876f019605948ea57559c46387cb4890812db641fc7ba814b007a00b4027802304220c1417e959f0f1e1dbc19480150196475401183590421542e00e8019002a008ca8556db803a006400a8023004a55142f7927304220bf436d56919eea052c01e802d009e) (q (ReplayFast.packedGroup 6 0x5dfe34e9632ac4b1a2cb125729829e5ca208dc15102354b6e02292daadaf0544b6b428781a60a1ab6cc14f2db15bb606896ecae9b06b40e756c581ba5b12a94c0cd2a514a7612a929c89d710fc275559f829e567aba4c0e32e915b4622a96d0ad77093cb5d449788be125aaa0c4552a81211e1c28846899b11d4266550b823a542ab7dc24d2df554ee0b1953aac73116cb1c538b84925d328bbc64922ed07060e0938a914f1a4c453553188a254c2a7ec24b29f9519e3349466a92319a4a48489d8296227244dc6e9113521a601a8868add7020cb75577d82be54d26d9c03b1b65590e2279642ad3f0364b4f568588b25a12afec6812bf94f4622793d0898711442615205889e48128f8c03723e148761d887f724395dee12e83b106c15de616d9772aeef0b6c9879552a84b0bf4a12576ba7b65892badcd030cda19a45748d052ed630aca5e874f2eb55d8e1059427094658c2badc62f1a0e340c3368ae92ed630ac3348d05070e5d8cbad92331176494c67986330b4a16840b5851329ee2d845e4977585b65b7abadd75b1a0d5dbe1b286c30fea496c2d3576b940633cc0bb86330c6a5dbc1b287f524b65daabb9c39b2bbe5b92bb8d221116a1c6abb7c39917915db68d68360aed733ccbb4c1770b495d9e1c4872aaecb4acc5e45763874a2f22bb0c39f02ee1fdc1b2575b8dda2f22bacd2c506cd5d562869232aea718bc31a951aaea316ecac2574f98020eb4631485584a22152ba4c24b052e0ba2ba3c14f07aa157c1fa9641ac821642b9dc8970fc60d02b9ac1612ab554e6202953908115cce22480d70eb15cb607280b0ae57152436d57298abe03cc09b5727807a053c3b65725a34a083ab8dc2350bc2076c0fc56f580e201ac17356db8b721602b68c60708615b0e32684e8a5d716449758134aa1b116ca8656bb8bde0842b48c2412d0305543b6516fa2de13fa08dc30702355966033850eac131ddc00c552f81ca1274a9755c7810a54bc8e1923b031d56463238657055546d60749332811f094c8da408d811e0234331554b892a152cb91554781d21442aa0c603099610c2a53d25d044d509617d8028a6b7077c9ad52db82b24b6aa0ac71328294d5617d82fd24cd4b762328482a5730b749ca91d7a47e1aca8ccc2db0d5d463ea3882ed28a942060af81cc9c475bcc07997509c431a3c16448838b9a1a2443f484b8cf61cba423d1fd1047193c397481191864a2a3ddc8bb230651221fbc3f70951188610181ea8bdb509425745eba48e0f6c36d82ff0051164e2eb85d3081114ce0708085238514be1d889b8899b0294233c26b01210fde34291c309550ce60fa902084ef03bcb5d41a1829655020c0c5790281030eb40861e816f10bcb7c8432803301dc00c40518cfa463a000c001009f01b4b2c4019819a027a007c2910cc500060078000802b12d42ae842e801f03f407d96908003013c076801d003200547ba802d001e422c0618051210a113405b80ff1fd206040ac8001210603a4b9a807320fe1144298908100825bf4b5b847b03225c9a000c0b702b201448428f75000214c483f81a1008200ec8408f2f089e036cb8141a1803a3dd405b80ff1fd2014484280010a6241fc843973b0302003c845844d018600b402780250ed21ddc0d0806b01c25c9476a847b2e3506867ba80ed003a02dc07f8fe900a24214000853120fe421cb9d80c3001e422c226804f030200b43b7878f022a0c143b4877700465cdc76a8079013a09cc1069021060e220c83a400383425bd2000c181016e03fc7f4800f21160144842844d01863dd4016804f01da007401180012e5606440358ed5210e5cc4b77973708f63cbc83f803b0ede1da43c7880d07ee0462000c0b702b20604007908b00a2421422680c31eea013c076801d00320054b5b8117008200ec00080030f1e4204797877b1022036c039844f20fe5c74b9983f08303032c05b8019002a060403780b7019642240c1c1b3039d06060ac8072816f003c8458051210a11340618f75009e03b40128fb7007a02dc0c0907f0a625adc0c1855d0abe4224840827708a2420c06a80d11daa3cbc13dc4dd036e54820c1c44d04f5060605b8fb7001e422c0289085089a030c7ba818303010cc63b788470b25060e01e802d009e03b4012855d0abe4224840844f085e09dc25a84c90eda5adc84188370b0e5c9423d84fe830300740c08ed501c213320c0c1832102113c05b8fb7007a003c8458051210a11340618f75005a013c0768025066241d40b297030196036c3b496b71e5e1ddc0c04331a102113c226802d009e03b40128e211c3a09ec29685330a5e5c9420485db0662420c24a9086866300f406a95910ed61e5442c81370c3e1884198833706721a24b7f427bae92045a0c1c0b71f6e00f4007908b00a2421422680c31eea013c076801d004a09ec0c1954b0f2e1e543c58117210e5cdc76a95912106115c24a972483073dd4007908b018601448428fb7007a02dc13d844d005a013c01185eb0bda3b540c18f2f08ce420c25d80d1083a1e7e40e805888cf007423341838046003c84585eb016e3edc0289085089a030c7ba80ed2c1241049a38183067e41f41ad81b5060a548408a84b50f12205c20e45ed8046088c2f64791a0fa0cd483a45ed816e3edc01e800f21160144842844d01863dd4016804f01da) (ReplayFast.packedGroup 6 0x1a5410e8880a49f493c90358cb8b5a1cbac64d25b240d631e16d82d11615631607092d0b187087430058c1913262fe92994748d9b1c24366578faea65e3a364c70d23061b22c5ec0cf1c453db69908a289ed73db43928f6aabef3dec7ba87251ef11f1ebca82d10f8d547628692e68d9b54743668899244222f4afb551d8c7e5472166c0b305995dc6bb8889ea9db1a641d494ed246562ee87a90e70a623e3ac5cc077019a0282c5bc4550b010b7e12282deb05f1734235982eb16b1d94bfc58b38b761d22c58d27d079561e6c3c8380b15f0984bb892b28d931b2444b58ad96e24c745ab58ab8b760b92c54c51526350d961ce8364b14f4b14a4658a588e212b2c51c457081962860bb9340b13f16f4b73581f811a607a3f0c7e10ff56276be09632b1370e1ca0b5341a6825232bebc38510965b741c2884705f21cbc1de864f2fad601ec0384b0b133059c0ea589789ea4242c4ac69d0c15624e2e3817910ba494ca46589185b65f42c47c459081962364358860b11719ec2fb588985b61a3c359588787460f3ac42c3a307954eb628b93acb107016c014588183be0ab2c0ec677272a0b4412d981d116161fe2e6869308d621f2c3ec7df11690f1e1d083c6a6371c1c1cc82f3263561ee8d686c8b0f309a41ca57fdaffa0d9ac3bc1770b4d61d60b698388d9318fc3648360b0e705e40b68a26a23f1aac88f57d98c265f62c38c38106fa0be41ca586f8cfa12b2c36c5e107e561ae1d08be6b0d3112c3b6586787865012c32cb150c2a2c6ac31d1e31479618634d887cb0bf05dcc04585da35a4a3428b81773051616e8d6928d22e1616602380490c21615e33082acb0ab0b6c1e6544da89a518a3d1c7a302fd614e1d08be2b0a30b44551584f85a22c0ac26c3a13095515e1d39456b0970874438584982de064ac23c2db2ff1576e9ca927d2bb504560788114b08b00b4018853aa9771a74ac2860d072e52ea915c5cd2455610e8ff8126a60f00940139306b08313cc96e55ddabba120a352c3ef0dc6172c234866b10da209443e92390d4a120ac1fc177307b0e6c1308364b07754a4141583987325122c1bc0110f3560d61f7909eb0671734349887cb0634b141b2582f8d2621fac16d28d2fc960ae01383fb2f6960a62d3864306c960663469818b04f190c1b35825810a063ac11c40909555a2e94691ad2d1560863d88192b03f041c0c7581d8f960a0ac0dd7e52992065ac0cc4f30d59605ebac97e49fe73fccb4a8f7e950f05dc5435815873641f2c09c68f241621ac438945d2be548ae37788988bff0b1491585feb02304ac2c1580fa41621ac16286af28bb085ca2e55df84c20b6caef8360b01b184ca35579d85f65e72c05c69d0c19602628b97e8af3b099cbce58078c9a1984158580585ba5932c01c2dd079955a6ab4944888fb11f435944058bee17cc22d8404b00319ac3338ca8afff11c42575525aa4a1da2bfec6c910f95fee86584811dbd5fe61d383ccafef026c33c8282afeb0e841e657f388ca1222bf8cf771fd6064476b57ef85b63002bf6c1612a695fae13482f907060dfaa02c38328095fa623585a6a52b1a3494a57e79ef23fb40c88ed8892312442528662afcb145cbf057e3a99e4afa9afc86d104a4d7abf0c4690b4d5f7eb7b80aaafbb543c4e157dbad6a021415857d9868e1c0abebc18906fd5f561ee840aafa71164204482390460dfabe8c68f0d5d5f3e311860caf9b044c7c1483980b220e427f57cb8c464f84be4c5f30bea113c1ed867d08095f1e16882db163d030e22580c2af8b3dfc7f981911dbd5f0e1d08c04824b058c09257c1809210ac01455fb85ba0ce2ae1c6670c2a57ecae1949e9037206c44357bf84a60ba2bdec5170b4d03ae07582e8a94352845c657bb87422f6abdcc66d05055ede3858517112d464e33e91a50be608148c957b58bee3f7410657b3ac8612b2bd8c3ab25154ef69228519277a22ea0c4c1892f595ebe43f8886af5b0be4bd680f92352544419457ad85f25724107806d049a048c19457ab84c20bcc10e87e786820b1490587e6a7fb099c9fe57a9979e0ebc53e57a7af4e0e7c1cc8bceaf4f30cc1d28b94af4b1a5416d9322ac0b02f4272414181ee05020a2d605028a055c19457a38dda45848d692330c764acabd0c66f0dba1792b82c68f2e095e7e34284b0af3b08040f5579b8312565a991c21d26465e02bcccc31141205dc67c57978d160b74b6f579585a25e4e12d9342af23098499092b525655e3e38c88a9235a0e7c37692b30c764f6abb6c8a90c765db2bb7c17925161cdc31d86392edd5e3622a842ea5430b6c950578b8d2a1854b824189803e008c0c457898d320b6c8ce928aabdf0b4c12d95ef05055e1e00f82672d695e1604d8eccad5b199c30a96ad2f015e0e3e688b4a7b74f6c91957818c2a4832a18c2ef2861575e17795d6a613192498456ff8b9a5bfaa89c5d52a2546262dc9188a8f31c4ca3c54bf8e2652fabb5c6692ed551ee33e947aadfb10ecb7e56a180be5a829a6c71326994d460249350a37711a48dd521d8dda4872ba3c43f2e8d5a462269690a8371b7ca0d52b98cd24ae2b82c6692331388e0ce8e22aa4f1c4cb82400381a2000aa36c1b903a104e60669526800b0344002406580ca04e2320c0f728d90d7e320835eaa3b18dca8e53ad8dc64eb2bbdc2f32ef5))) (q (ReplayFast.packedGroup 6 0x4db235ac6b503a10ba607382e898731a2c16e95cc9843117cb8a46b58d6a31325cfc69727792b1633c809b23751ad662e8c43158a2e7c6108c5f0d6a30e49b4925b118263ac6308e9b8b7a30be3a79224982316f49124b9f958a317c35a8c3909e2310c9b4885324b64a3443588c110b64d642e28c610b0a1d3c37e861318ba19accad4ac598222b149468c5d0d6a30e48b098eb18c2317c3a793752afa310c61785bd263a3082562cc5f18224cac3fd8ac496830ea4bc44ac58b524dd43a78c6118ba2b145a08b9f26ea1d3c6308e9b07952e7e1a48b9e958b5b7456282dd1d360f32995c6b5187230bc2c3931298bf317c9958c610d6a30e462186eb25361a2c62e598b89ea19a42e288ab0e314cae62f8c5d189a1ad461c8669333255f4cc583970e7e0b6cadb88b11152482c435928d311213e4608932b01663884321888d1885662e33487492dce308427a98893322222460888210eba662c96e59998d6a30e42de8c211886662628c94068d6b3134ccc86b518c266245cf86ed0e6631744608763333b13d42e4599b85da1b9c44b5999984216e4ccc8b9f0e620e941e08c5d05b6558484b59998d6a3182ccbc16700e6114c22e84e4aae70b6c12d97b89d370e945cf4c558eba1c7235ac5bb2ae65b9c6108c5d189a1ad460885070cd611942dd96e7184213d4cc49889110e310c415870b22223a6c25f82bf10fd1ad62dd96e71842313427a9989332e199c62a8c4305b61724430885d10d6494c35a931d0c264e0461759978b761d2462696e7184213d4cc85995aada664e2a5959ab3231d3c62f988911121d74cca532b89de13d49958c20b31b14842ca857caae755cc626598b87d2662aab9cc5d05b616eccc4957d0e7e6634608999118be19a46219993332a22c4435988909de13d4ab98c20b32b19a4ad89321331630bc2018c54b32719a42318471184213d4359888924a61d742d086bd0e31664662e998f8e9e55f2cc6cc5d0b7655f416d99890cd613e4359888910421d7462e84f90cd6310c234848307d2662c3a78c5eb31722149909553158a3154a138b40b3131a3c62e59878b4a14344315985820604facc1c387093d66060af91dea853054c0789428b2ff1e3c08c483fb1624c823eec83f0fb965f6904920cb2f7019c09047a58e164da428c8808802300443d2817eb2f314649735977b05e22a2cbad7a125de4c82cb9c1772ca5573e02884032b9d65c643587f2b2df11a443e535da45e090c30643b5876a4d72c17c70b305d61b6223986cb05719f4c15400380fe000a002c43d0009019602e8064b2db174ca0a548b8dc6522ac6dc6e931b548e63719238b00319a4c00529d80864a72b7dc1e32df565ae8ea8073008613921f2c71307c91d7e374875ea31f1b848c745eb809217aacb1c67132c563f617998fd262d19161308645262d65a627784aeac63099cb185967877e1d22be4d35b2f9165960f2822ab2c70fbccaf59618ece0d82cafc4f125b9657695a9316b2b71a3427a86acb2b30fa430993aeb2af4a3498e595584c20d8294ac66b2529654eca98b02a79b4f3438d5953aece2dcaca8d2ef0e31653e92a89ecb29b099c111594b87b6101aa1bd18324a650daca4c6c726cd651e27a86b2b28b13e433586b2b2871a2c356594189ea32cac9fc177145d64f601f803d068964b62a9855507fe64b2c9dc1df2d7564e61f485e8b26f195425859358e1a1a64130887cb26716e4b00593184025e1aadfc20b2b7e509ac7bc2f30e1a145cc7b592f82da2a12638c4f509f231c25a3c4f9168d5476a8e978eb25b047c039576f87d21562bb3c6832ecd4d769ae91852edd64ae91088c30fea496c28c92330c72169aa14d429023164a60bb9448b24f2c0c0bb898cb24b05dcbf05923885a160ac90c4f50b895e3e34b923285330bcc1d8978e85130a2414c8662b23f08142fb591d8ba20bd43b8591b84b60b4cbfb57d78b5a5f5ac8cc26101360b4c1b087672f714f6eba993da8503096c1698280b22f082ca1384a3055164561f492dcb22705dc54141478202051ac88c5cd1aad63d617998f4b21f5f04308590da9aa05bcc6b59098c8e6422c85c6690e316426ab684b108ae143ac83c2f9065a03e4ae45905843a2a2aa2ac5cb28aa4c82c81c1131f49640621383e6ae2f1a2c34b8cd8a9c3538445753dda34a5c8c9ee479f8f3e5c5ac7fc25d243963f610e87f10fca0d02186c1130ee20c329f1c4650d5a4f8c25e5475915e22a444c928d28e91fde3fb8368b1f71d4cb99576b8d165daaa1bd43706d163e61798bdcb1ef4b04bfe88bd0c6e2262c7ac25d29aa4ad41b0430d8fae0c32c06d80d241963ce1248228907f20fc29c58f18d3263be447850d248963b61c29484b1d71a2c92258c1811a063abfec70b0e6622f4c6088baa93f097433697fca607199c169949f26064d0ab98c0852e61546e1d9869904c2546ac74c16d076a59c491958e7913221442d058e5914e3552c30c46b30c1638e3a387490d421702c70c1ed0501637e32b82aeb1bb22bc41e8538b1b71a4430058d9a6fa4c729bdd37b0e35635e907948cad8b199c43e4245848a5b12c69d8d3169d63560b6983cb1a72dec2798b56b1a35b8c3e258cf86321b6aa34c45709c5055e12d82d128d100d601b8035065905060ab8140b19b10b434f9632a9670b44a5948818b9a) (q (ReplayFast.packedGroup 6 0x371e70b85fb1d292546488821d12a136e62ec85d31b720934107967b2cde0c7c3a88e6c9b7338e43a88e391b7237f46e39a172cf6619416e9a2a9b7338e46e39a170df259d43a8967b30ca0b746dc9a2bb456387a6dcd67b1bde36e4d15c25105d1685e71c875134a63a9e73487251d5537f66fe8e838e4a1d426fec6d50df2154a6f7c3212cf1371e71c9a530ba61d44b3d86f934ae37bc6898dfd1d0e3a9cd15853106ae0d646e39a171cd137be2e98d671d0638e43a887251c721d44b3d8b1f0ba6359c96880e701c237ccd1e8deeb4af59ec58f86d50aa6155c39285a9196a290404d96a71b0537fe75a8e890bc237fa71cce390baa1764128822734a6174c75a8e891bfe385c2f08d63043a2fe271cda530ba63ad47448dff1c72178416d8d66a48f06140c392469b7336e47185a2b9ace68ac5c65a55836a4702d29d66934a301ac9685a4f8026470ad1ec5e134796936b118406b107360c72884811cb1018e2ec85d700c6620ad25c43d2d6d69261f48556b48f0ab41c84def9bde17847145a458932101ad21c5d50bae15cc2195a418a9e68c2d1fc159039968f613c8d84a61f4c3c9905a3bb2a2178a6dccdb90a6238a2b4dd69b1d5536466ff8e3904f23642d1cc249044968de36a86d70d9e06c40d5934eb46b174c2ea9a2580d66892d19c6892c2566f62ea85d7337961962e985d530c968c622c8592b45f1aac71c5a2d8ba6176414a824b041d5a76b4e8eaab45707d458f4e839bf217847415a298cb21b542e986490bae115c22c84af0aaa102a063c4b5018d689e230862cb44b01a43165a23860e40aaa50c45d0a1d5216a508d12a607096c9814035806a5212d10cf971ef60aec78a52cd88ba4b32d0fd03f216e09e47845a1d8cd21c5ad0dcb651a1e2bc468995c31a1561e6c3c837aad87191cb615a198cfe188c2f954e1a9c21c62d0bc32106b55c4e3239712a277451c7ac84bb227568568a5913f09763d72d09c05b26656846350847109d9683e02d80610a214e0e929875d26ce1af49c15a0d9dfa40440c88f9eb4171d749905a098c2a1ad2d03c69d30b1681616d880531115c1e9b48c4531d6312201bc0372e0d680e12382228d83096c33b83a90d321c242348885116222a443e91610d821cda95dc25b2575680637683a5260167fe33b83a929e21cdabc3c67f04065e1acfec0450092160acfdc3a524c9636e9368beca7274e4c05d58118dd2087493683b7117e22f443b87e53022636a9e9d7cf0cfe188c9e9545d8c4651727ecc55f1fb167e619b821e90e708743b0887333ef460c98b59f588e20fe4c8050f189e24522872d0e51f1214c487859f3917667c68c199ef873e575ac95d6e50ece5e52c24c70b280e1b1cc3042cb82266122161c2cb0c760b0ab9dc5d9045638529bcc2ed0dce0d24b9d47e98fd2180297fc69525fd1fb634c87ec861b1c2c28b86e706191306235997926f213021b4c519325650dc1b488bb0c7648cabf4c5192fd167b62288432b3d71afc38c47618dde1d82cf4c5150dd61b32c7ec6f131f91dce3718772a7db145c9f656498baa10b434f99230db618440819648859b0b3427659e788f202fc276541f82ee507ab62c5cb2d89658633699612be961ee3868719116222a4c3d99acb3cb22a438e471f8e3e0d9acf1d221116a1c72cf0c26106c9562e072958ab3bf5b94cb89890aa330e7c3f6c7ed33be1afca8c59dfa4661ae43f6562587625892a18c39d2861677638c86bf06cd502e338940ab3b7496c460885724420e7c36243e18c2218341f0978ca5ff0eb498b821d25fe0b12cecd35b0446091c19359d7849e083aceac2ff04da0e02a64c46929914fe69fc918c9103096c1688880b16b0ff42ac57eda51a45842d285a30c721b0c91954c98b4a53240e947618d261d82a1ec723287a1ababbbc6e702260c42a77c1272d2a53babb6c2db316a22d2aaac3a32aa952261d09776a72f0e0cbf582f929124e5c8c897eca7b71b2c36186bd073e5d4c9ed976d0e315a36282968cb3a70c9cb9a832caf9313e43359888a8bb1a74c4a97c90c194ad695a995490e31a3c33487191162482c169887128ba5452621c66f09e2310ace8c16d1405601e3429806b39f1b2c2d3527da72a49f48af59bd88aa10c213ac5cb3379077611b827503ba07dace6c3a122bd02663a980990eb1672e33084a885bf037416f539b83524e6ace4c40f3129671e0b789dab38b02640ca59c38eca6212a0dc3ef27764f54a0d59c1876e5daabc4c5c901ae035414153eba51a4faa286d31d0a1a5e22cdfc86d247166f6339921ab3770eec1db895cb373109c27159b787525262cdad22d251566ce33795b0b363421c7a082b920a966be37591728d8b4a2c39b863b0d8966b61309860b3531454cd459ab917e526a29dc51707de14ea988d311204d66a62c38534b0230d142079810a487199c1f7924327754bde33383ef08d2481c27c92f6b1ef1bb4c7b59a78dd64fa2cd2c68b2515490e9219840b3470b6c1cd927f2641668627a9888b33f10a4b1942998dda0a62cccc6692b6166462138582ac975074168964aaf131a5c3995755aeaa223a5cfc46b173d5c56458886b2e0957362e597aea6db481caf6948aa6571d3cb7052958d42138a8ddc4e318c3114c2194c5f85b64a5262ec3e90aa5313633a86c30d724df49b34c438dba) (ReplayFast.packedGroup 6 0x29940e740b18152377c6b18df5015203842e985d70162128cab584068163038499986591b7a194405984e71ba2038405881d714cb00e436a806f00da01742c9890fb25a1b541ff855502be5c0c09040b18daa03842e985d70816101c05880ab0aaa01bc038845b003a0484bf58de7121e1b5460d817702de15fc0d98a6498373a8c487817702de306c532855f03663752487ceab0baa17644878ccc9beb37d4054425181c209426fac0e11d52094625182509ba3174c2eb8df51ba236f42518e989beb175425a92050976377e6ef84a31d1d37be96887029bbf174c2eb8dd1880e01bcb524dbd8ba6175c22b9a449ac7358c9568dd1015236f47544dd18152196436a85d30c92175c6e89a290b26101c2aa91b5095d374605980a90ca219642ea8e6d09d248146e88ddb9d3a12ec7484dd181525a142ea92050daa15ec6e58dd70ba633046618dd10c2a33126e8c0a92d0a1b542ea92050af6174c66085d71d62116c9b28cc71b9f1b743379a3a9b970564b854dbd8ba6175c04284a328725cda6dcc5d30baa4bca6dac6d50ba6175c22d9a4d2e81369630a8617259d361639285b09ac702a40b48d8501f2358c2a886590ba619242eb815f035a369420391c5095d36960af81ad2765361607c8d630aa23aa26b1c59300de048a487c5fb044e384a054ce85015236f40af81d103ae06dc0dc80e71b4a39c415d8e288fa315346f743d9a886075a128c0b12cf616c20b4c15f25a9031e2ea85d733d903060d796c88153030471480a91c8a031c0e881b91d0904fe0d581d0818f0f1473840c1815236d472240b581d268fa045c1a9011502a696b92d125a638a405a80a90eee038406d8d851b4a030403b809d0322377c0e881ad1d0903062e985d904e609e4a888df4815339fc06b80d101aa38a46d28d850152394205ace17021600b4706803f018237440a58dcb0fa21da405a8e7f01aa05a46c240b59c1a03046e8814b1b9600b401f87d10ed2032c07780b5027e361406995791c5102d6065879710321174228845f1d0239f474396d90abe17ec0cd80b5083a031c6d241698dae174c2ec80d701a238a46d2825129fa02a40b291ca827f03046e8879701de1b5c36785d502d23a04b4793511cfa04fcb6c4169818237443cb810b0daa05a41ec855d0b3e59b42ac43d982d20f6444e47d18baa175c21c87d1121e1bec74384411cfa10c42648e84921f10e436b86cf0baa3a0421f968f121d1f466dc8e7e827f066c8e040c18fa239c40ad8e0d1ac638a415c8da5038a04fc00e80db018136e622496a30df63a026b1c7d11ce236e46b187411d11358e1288e0d005a19443a286f71ac61be41738e871d02032c0a98dce9b7336e41e147d19c1a1f4415b8da51c520374abc4dd9836607426e5c2351b963a1a6e7c03f046a1da26e5c6f71d1136e60d881af1ce21f446d24db59b6a0d1cb1487029b6b039cb5f4d638ba6175421c8d6325e63a1a6b1c4391c721104d218e7c92231b5cd1683292a2d02a604180a8921f4d4473e47d18baa1764160822b1c190b3e3e883a1059d1f464878911059e0e5c32d86d72b060e9c1c0924714c50b3e6dc82cf0fa21c044a7da3526651f466da82cf8baa1f445ff85d317f237643098d63180a19bc99088b110d6372c167894f1805372e6e7810b0fa2270c32d86490ba62fe46b18c051bb2184c99088b110da5e840f68dcb055a024c45987af0331373e3e889c30cb619242e98bf91ac630146ec8613264222c443697a103da372c1568093116a1d9445987af1b721b5c8e98b3307960c1c0cc4dcb8ba61f445fc8d63180a37643098ab90dba17545ff9a331805358e6ec967b1ac61f4455c8dcb0e4a0b447194dcb9bb21f442e98bf91b721b5c2ec8dcf180a59ec55c99d7064e372a6e7c6130baa2ffc2e98bf90dba65d40f68dcf059e300c34495149bb317543e88bff0ba62fe46ec8615180537663e88dd91d4e30126ecc7150ea1373e2e98bf91b72196c36b864905560c9c55c8dcba5fa2cca543d873150e25d26dacdb90dfd358ed1a97be929f1a2435747d18baa176411587d10782382c10e894f1ada59ec58d82d105c2389a4a7c5d50bb208ac3e883c11c16174c10e8d632f2268aa3e8cdb90cb61b5c2e985d51b96253c1bf87d1043a358c51e8dcf2cf60a6cbf58d6d17121b7433782ed0692376c6bf819129c11f462ea85d9045636e470183490dae196c4a7837f0ba636d451e8a3713561a541c183851322290c97c9a0b0fa136d62ea85d90456253c6ec86d70cb60dfc6e58dcf053635ec0c896ab1b69373e1708dca929f17542ec822b129e382c4a8c1ab0785253e6e58db90baa254410e894f248e0f0c72183371b9e056495f4dcb8baa38544a8821d129e372c92383c31c4e022c15c8da29b9736e432d86d707020f0c7238e1b066e06c46e54e478dae196c1c085d5043a36e415c82d116365fac5c483491b3a07247234e158baa17641158e0b078617542ec822b03723852d15c21d0d695eae3788695075a5eaad0bc06f00e20d6ab3ec187078559be6a886151ab536e6b378db90daa174c2eb9a5123da164c20393652bfa59f4c32c16506b601a4968567d86421be42aa566f9b7259bcb4296758ea23ab2b37da531d2b1d4437e4e6d8ba6175cb3e4dc79b8e3ad271cc447089a3a0270bc5d50bb258f26feda530df9))))) (q (q (q (ReplayFast.packedGroup 6 0x358a01cc019008a02a4b4280db1bdd00660548019008a00e405885d30bae074466680190152011407b8d931ae606446cb81ad1b5900e60588e6d2d0a03dc6c980390daa174c2eb96b11af2164c2038da70a5a588c08d8da303a2066c0e7815902ca36546ce833504ed073e6d48daf0baa075c03480e7044a366cb418d98816303dc05881d70daa01bc0b385550b2503ded208cc11bde02c62e985d700d603da022c0a90ba6175c22d9741080e01142a880b12d5101160548019008a073c37a845b1b72366c01c8db50236368cd1c82b71b31046e0e881b1035668dc08d805c839f036cb2e81d6808b0064022408384aa47da022c0a90106073c22d8044839f020c37e40f7880e02c632c864901d258b2041c16725aa5a14d208c1b0072196432484af01c2059c2ec85d71b62010c0418029039e1b5436b81af03520422022d6690e0100660228019015202c4b588592816302a432c85d30c92175c05880f702be15440f884072d4a12ba0f8c0f73482116c0358dee81ef03dc0e8411b8daa1b5c367805b01c24d3a07bc65b0dae175425a92051bb606b40dc838101ee1b540d9857f016600e4367811b269e23a446988e111a210541d68e7282371b5407b82510aa903deb4286590c92174c2eb8459080e557c25740b1815205a473680e90daa4ccc2aa4019808a03dc05485d30bae006422b8e6d01d236f4203847b0162361c48795288163115c2ea9205242a164c6de80e91cda02cc0588a65034e1654b474019816602a401c86510cb21b5436b86cf0baa00640f88049240a485408d84e92cfe15e46da8d7483e3174c054801908b617543168253049238ac15c8e0e803302cc32886590ba6175400c811b09ce236c74940199aee02cc6bc8dbf1d26174c2eb81f11b0e00b43c6844b0cb2194405984e701a200ec2e986490baa11ec25780192d0a27dc4fa87791d1a185c0a9876c9af300e432886590daa1b5c36785d30baa175c0249205089e4854b2184e9080e59fc2bc96231aeb4ab49a7478d8166194432c86d50ba617542eb8e8b240a113c90a964309d2101c296967f0af211ec6e9811b1b82588c0d08d890f1e1dec00c411b8ca219642ea920509d248542dc85d30bae113c20396430c921544b1680b081ef011405980a90ca219642e985d5081e03dc08d878d09ce3a7c46dc9f71b1e27d23c6c6d50ba6175c22b8e6d01d2164c203847b0f1a54a40cd88db3132155246dc15f0f1a174c2eb8457080e11eca94819b26e51e366de8e6d1b19046e207845b02360334067878d1b7a36e46be411b8ba6175c22d840708f6103c08d877900321e346de8db911b635f2487c19b0161236e15c9a391af51e362e985d708b6101c05986510cb21e3208dc5d30bae116c203847b081e00ec05986510cb236940cd952902361e362738d890946243c46d803304a6092471782b91c21046e6de878d0bae174cba0852d08b6175431693a7045a093c6bf8d79005e046c6e28d753482362a6d2c45b3472369470882b91b7238ba6e2c43f2d013696074965d03a9363e30a89f881ef02a407b8d7781c209446b1c90f03ad333625181f1ad62101a07bc0a9008a19642078651016613bc27380f703e25a1495686d50af6372c6eb89ee99871544bbe41f18ba6196432485d7095e243c203806b2e9a3aa207bc659081e194405984ef09ce02a446d80390c924d2407b81f1095e306a0f8c0a9081e196432880b309de139c46d8039269203dc66686d50dae1b3c9a78cc312fe03b4068803b2d0a07c46c58ea502b2174c2ec81b3030650fc073820f1c6209e46fb41f18a5a37644bf85d313ea17646e296f1045a07c41078dfa999b02cc36a88db0dae00e4367934f02b2164cd1889ed00d6060c2bd89ef1d4a161c4f940f7881e1b542e985d7348203dc2bf89ef199a15442c9840b13da27cc944847b0b0e066ca948d8a999b3a8c2af8dd49987196432884e70ba627d4b3d89fb0cde1b74666815f32a2174c4fa967b13f61b74337865b0c92330a666c5d313ea59ec4fd86dd0cde236c05480390daa196c36b86cf0c924d3c0ac8719116221b4661c5e903da48041564c1b8daa174c2eb840b080e11642aa40b1921e0732022cd63015202c460d8045198315442c9806b2d51248e75a9a2f1d41011605480b31836248c02286590cb6024401c86d50dae1b3c6608109269e018c02ec05d03ad33060598c1b1982539c0d98d8f03223712660c9232d0a1b542bd8dd90afd248e73680390ca2196436a86d70ba617540249205242a590c9a484e90aa215e408440459aee033401580a9183639b46f196851bca00ec05980390ca2196436a86d70d9e139c6f084bb198201142bf934f12463722022c659015239b432884e7007201149a48cc3027a0742661cde903661702660cde11cda378cb428de508921b542e985d50bae154420597412d5e11ec6f6857f1b92053c2af8cc11b4a330a60dc90f2ade19642e986490bae101c25780e926661b542c985550c9219642e985d7080e05a4257490f80721b542e985d700de01b402e806702ce164c487840694cb196c32c809100721b5436b86cf0ba619242ea85d90bae012422792152692101c2578505099229940e7813d231269049a74a6582ce0192058c0b30152194432c85d30baa175c0708dbd01624814227921509d2101c2dc967f0946) (q (ReplayFast.packedGroup 6 0x22c4419817712610a0637088ff0dbe24a492588fd0cee0a04492803100321c4c17c961f125e6624498524b91ce56f4490802b005a492c0cc89450f6222d4a4b94592c9624a2adec281124a19d4b3395bca5df19fc13483832fd6082c9cb97daa49719bc99092ef2495592e8c888feab7b00ac01897f285030a044a3524b805e00c436e85e885030a04490966912610a06140964b0d690a06b4088b1321619a436e86e1128a23fc9cb88fd249656f4140568190d65a0436e924b12895a063e5886d08e219a40188019005e17a44a2867d050223f48f286a1129a67044844281805600bc140524b8d1e19a436f86e1125223fc9c093970c26492c47e56698cd200ac01884690912599e4128e26ac97251c33499e32c9559563e58e26ac974c5c484417f81e6067c0bf530b845208ac0388027086120be37784150d2611ac28c882f09794b3698592cca48f4c2c923562da616665aafad30b32d557be985989cabdb4c2cc8755d7a61663b2ae3d30b2f81464e9859192a5b74c2c96d5355a6164d52a12d30b284917ae98585ea811f4c2c04755b9a61656e2a01d30b280550069859400ab774c2cadd5513a616544a8c4d30b231151e69859478aa034c2ca8054bfa61652fa9a5d30b26950f9698583e4a69b4c2c9a6534fa6164d3a9a4d30b26914bb698592eca5bf4c2c96f4895a6162252963d30b258d499e9859266a4a34c2c9285273a61649ca8ead30b23a94656985919480534c2c0144073a61601caa75c69929d555e676c90a70902427aab7ceeb04f240c2ab5c6d52ede0062aaec2292882092438248978b961b941768896aa6f18d431d99b50e314af634e8226906f4c2c22e92bc815b01c424c80ad04121032280c077019a1de441b80a105a61402a88c3a5330d4e463479390a7db1c2c9f648338cee20ca003c237000d11fe383847ea9fb058caad4dc58082371201ac2f900690da63758368a9d71bacbaa54db8736592aa4fc70b3359524e36f98d8a6fb1b749be52a18cce4a82748c6d11d213a362798e8ca8eb117cb33545581b669520c1c15903050f8632a83e0a88b1754b9d543988e25a3229dc6e30a754bf637392fc808b10ec02253fb8a4e64029f1c52733e94ece386949ea72319b4af7518f8e0e463a9bec70728a94dce32a9908a6cb1c2ca3a53238d124c8a950c68925414d4607095c6a3c3164c8f052fd85de536a97ac6e729b54b863709770a5af1c2cc3052cb8cda57d2352c70b0d4948e61d097a4a45b0e94bd1521380625bf28e9c3993251472e3359840a20b4c2c230825325bd417e3ae918305de51c431a8360a0930e1c42550258cb60e027c6c68123c53ce637394ea9e5714842ca85549d6b191c32684e698434ed437a93ae9123481caf6923890670974cee44e182c6557226cc4e109b2198a407c57128891e164198890882f12c4257845701bf037c28742878a3254720f8d30b1841001e13c8287000e07e205dc16303e2556a004c785101e02ec00484169d6303bcb6c4ea78cce19a45fb4ea587aa10ec1fa4ea3ae5a02ac14f96f68f3f01042c685870f3d3a8629092f49d3f17f443ac87509793a7698586fd0e0209549fd4e93a20e3d2c25d910e9d23058c2a1955a9d1f1a34435883109e64f8a746c4650d1a12f2745c2bb1d130ae482f4e879e6e3cac15b8f4a9d0b19b412d95f49d030d7468581f51d021f5c8d697a72bad3a0668586e52a1e2f3a73fc021004a063a73ec68504d602941564e73a6161b64cfe9901005139c65488a5b0762299a0adc15b330939b60a781349ca313e42798c1e8a7b0e148d445378a7a1af429b4e478fea488492d88b50b4e3916319871c84231a0c15482af03c2084242ad30b00e6215412986fe9c8764a496297e09c730644b6b4e31a21e3bbc24091049c5f1b7c9be97bc9c5700c42408443277138a632386570561389e458871c9c370e84c4b4e17ae2a554a70acf3921320b048244e118cc212b2707c2d32f25236e24088da9c1b3b54baf907e9c170b6c8464e03873263f26fdc7290d060e2a6fbc1791beb14646664ded84c24bfa6f4c6e5292503de07b90c09bcb658c909931c9bc708743b04de18c2666fa6efc6db1bb70c4c997490f8ce6243a6ecc46b24464c726eac2f33231374e33383a90d324a8491e92649ba306447f74dc9860e3b726e0c2ef2a3536fe39290249b7b475cc8547ed87661fb26dac66929e136c627c914888ff19d42e581f51b6245e48c688b10f9611fc43e4db1902a22bc8c6447f88fe0a123f6c2610fd936be10e9a009b530bb46c44da7a53248b4c854da58c9e12b26d1c3a505ba4b2c93d4d9d807a0cc26cdc68b0d5d366634595f29b2f463497791789b2b16142e34d9388d24ef26c7c03d2721362e361929894cb29942584d898b964b826c3c1f52f0906961d181a49aff49e49b44d7d89ea35ee93c99789af314646bbc669280d35d636c85589ae71b642ab4d638dbe62a2666d6550b45330693c931c98371a141564a6588e2143a487c5cb10fe1f149a148e98862160a470c3ef22f1236e06982792e361efc3dc87f90ef261b400480a091a30f5402c96fd103a14b4a9b84168f1b113cca542518e1e1c4c1c741f18a861b6a0e7d3e91399046e37689ac81ef0c1c7c640b1aeae2272054c6ed05e60da2022c3d5082d00e6220876e803302a400c803901b6) (ReplayFast.packedGroup 6 0x17844c4579389ea2662a57ce51295e313a728ce51181a13d4603501d9fde4044355901caf1f40a413c8ee4af0b052c71157718d16364abb7d16124f53a065b28af11d0230cabb0d8b70df95d7e1db8aa8962b0ecc58a5759acc60e6c6295757ad9e088abaac5d3276a5d4c2d64df582ee37d2ba9d3b50cf61c3c380853f0a961b6cbda81e30bed4d76311935cae9b10d42ca85acae8305dc9ef573b804a009c181401380265c0c0c7573780e201b42cf572988825412b0bc21d17394dbe59e82ed17312c561d68ab88913460c92981772ed2168c32184889627675c193482385f20e144114b118c661af42d04b0989f24dba4c4c989162a2d045884aff8dc20a6257bd02721720c1c7c14ac3ac6a083a559c2fb041d292616d83ce93132c2457f8989294a292456185bb15662bda575c2ef06c12b7e9f5883a95872c44abe874f162652445618af705b6585c5759497116222d44358765311213d456f9719072e0f32b0bcb1115862bdcabe874f162652442ca871d1162592c435839731125c6427a8ade91571724455871c95872bfc588957d0e9e2c4ca488519280e2b7cb94961715855ca6588957d0e9e251c5894ad58db6154c1f4801895672b541cb8ab295ab627cb9b4ab3ae762b541c583912e522aca56ac5192e762b0c56a8ab2ae775854b9bcb0915be35ec27a8b1095ab05dc8e98e4315aa4ddc7238b12a6ef1d3c9bb5729870a2b0c1798aff0a3205dc8e983691c861fd458a8ad524b61d3c608937515be602457547bb8f765892b8fd9d300da0934aad8328ae3b685cab2850f2e37019c1ad5715860206141bd570b8d2a630a93cc16f24f21692b7ecc03176e13e45f856f19462290427c89ea8d6f19ac27c86b6adaf088c12382490dfd497692e822290bf20f442f447d8d16097416e839f2dc63e14a8f888708f95b261d286ed05e648b4ba999e4aa2311a4a8856bf8dce0bbccf4551984ba5462a19c06f28655aae1278255065548c633c9230ad4b349c3e38afaad470c7c106462184ce1882b47c45b2d1b0f7c2045685864e0bec111538f807a5ca421f938ead07036c0e0568181aa5d12b34c3a5263249b2498c68d09ea24c231bc6390c6e639a3bed71d09021df21f8c80707e1599e2e986daa7bf4f7c8d0564b916a1d94458886b2bc30b6cb8297d90791577ec6491a0ab7b1c7438d862f0d724a6a8b2d16522bd52a644894a92759543e0b1854f2e3d4f562b88141836605029cbc1b9257d4dee1de8748a6af1bb48d0925b0e12145c2d086390c7a48ccccd88baa5fb188c37f524b8ade16fa924d18b0b414856311922ea3432304a4c517f82ee50728bdc6252551402636583629f3320ec3eb86e702264bf4af085389f0b097434582dd31a25ee226fc78d09be623c2bd4ef5b06260223d1c39b30f51e063d18780987305dc9bd494d82ee25124a5c2610d1e0b6c334980f0fe622c4caa86bf3215251e1cd8928928b46f4c1e493ba3425c4244fc3cd25f6227a498c5c5311a1ab2497d36902ee5d62494c66905b649fc38e4925a42a139a490c3a30799242616997d091ff1c2ccb748fd88e60f9a47cc12111cf008c10648c58cfa1c4c331923b04de60ac01448338cd253c4c7548298c66168213ec02b005e0b7413e47ad8dbe20cc9ea990a8f570e7c91988bb23061d7438d86bf22f51ea61cd95de8acf5b8c3e292ca8a6f0e94a8e4485805600c4232866b09e6121219ec8a724924d62142c33d0acd065e498819711cd0a0601780310dca17a20cbc02b005a0a1431a863305021ad40bb81970f4e4a348d685a709131b2c1b34281850a0a0424488fc850314dc14282690502252c1c3802b006200b43d494ef1f0a3b047c484a30b591ea6140894b070e57f4490866b128d14de14286330502252c3878031003200ac01682f9091223f4bf5816b032e1e9c94685a70a261b6a244c66d128d0a16140894b005600bc01687a9050a24a43d686b509121b9c3d587c911fe065c1c282f902d60dfcbf5894704b24b2c47e44898f521eb435a828112960a1449486e3128a19ec35f86bb0d721c3c4628031003200b441e853727da23fc24489211276161c4978385272e0be4b109479282a674c47e874f020e149c4a38205129a00a461c818711f11eb635f86bd005600b40bb81972d161e9a244c285125200ac018802d08d21224c0d882902d605dc3e689090d690a163d4802b006200b43d6892108d21224142882892130a044a5802f070a5fac17c88fd06fe09648bf47ad8d720a044a586812bfa16a49ba87ad128a1b9447f83852dba1d3c35a88fd128e253412e868b2ec11eb60158031005a100c0288ef51f320a8419297b5003e008ccbd91cc8f530a044a5802b005e00c401687a9032e1eb43d5886d104a20f42f494cd128a248441989292bfa16a420180511dea3e64804832523be019c9ab48338a2e61123d4c16f02ee23e435a8833124a1ea4b0a894c8f5300ac016890924da22ec3d48198906705dc35a8833129a24243768281129600ac0178031074a5474bc78517117e22f449488250fb25334a87892111fe0e14afe483382ee1ad40b788f90502252c1de883332f224bc3a798b2906700ac0168857050b1ec40cc4281805600bc92588fd0cee0a0438c88b10f96096c1424281a49623f44738677005600bc14086b504ba0a143e287cb235a))) (q (ReplayFast.packedGroup 6 0x494c45f886b24161a2c2d48a05143e145c286945b27be16840be817b0c8618cc23682db31124844710821b09fa4e4a413d6dd0da61b5c36c831505d6172c41385a911e6287446a8a0291e7199cc4882eb0c2618543818585324223cc47f935b2df123fe2e589ed11aa27c2479c5cb140e288446ac6e32f6d209e10386830da61b5c36c831505f60bf441388d513c223cc30986150e0627942c2992113b2544c34f994d0c1923ce3339890904f199c148868b329607b4b6e86d30dae1b6418a831d0b5a209c50e8469277a28442ca96cb0e060fa430985e6904f576427c86130e061614c1842918522270c413884d8e9e5d9a413c291137e07b431e994b05d625e412e996085231b4c36b86d9062a0c640f6863d0522209c3a791b72f49209e520876713210a4614897670e9e5bc44f58a41041628dc33385cb0c7a289c410c4690f4b1c3413087a485235d9c3a78a4114625b7434185a9141a289c17e88f305f649441058a370cce0c6431e870d0dae1b4c130923930da28f434f91e32c660a2414884292b711e9634797af31111d9e12e93050ece4b2a31bc6372ff918f617c882113aa26b4ca586d90dae0bac36989cf0c7a1d3c4eb89d30dda218c45f88bd10d61f943d288270c261c0c1a38315068248bc10b89d10cce185435a860d0d3e66844e3482785f2652c4d688631176494c45f886b104227546cc95d912f627141c495fd139a272428b85a10c6662423d2c2f9329626b44e7882113aa18f43a789d710c623043b18d948c7b0be44e7882113aa273431e88ff26ea27143d287012672161441389cb138e4da4278884c8f4b0be44e6882113aa23fc9ba89c508d25d9c4bd8679139e18f44d686d90dae0bac3698313062e0c548db89d113a6172c16e84f924e2165441386fb1396141c8a687a50bbe40e2938c4f90db2155c9f383e92bba1ada47fc63d05f2273441089d5139223fc38083132fe523fe4e78585104e271c98e928d10b6171427a89d2904f578c938463d85f2273441089d52ece25ec4e789ad3296275c0e888632342066c45f925b104e4b74a5d89c90a2e4c742d086430c6618e431e82d111fd52ee17c882113aa5d9c4bd86d926ea271433c9369139616e499c8595138e0c5c2ab83e932bd4b7617c994b07824482831c3f90051208617c994b135a20844eb886311761d7445f886b110a4c844bd89d128d6184cb8289d290430be44e79063138e274c33484f531122224410875d110a6664990897b13922744a13919107d24b744e25271aafa274a831d06318220742831c2f913a60be435089ad3296418c4bd88851162482cc09984b0d69418e35082f911a64d5436990630dba1b7c4e889c9284e644c1fe826b2849418e17c90630e82234c9aa89ad05b61a3c33486a12a2a642c30988b128d6482c43b886b13a2581cc4486b509de49c4a5d506385f2273c17c89ad32960becb06869d0d6a08ac10e90610e7a418ab06c2f9139a0bec3a6996312f665ac4e3996f25ce1af4b0689d2b2df26b4429925b10ee22cc99089d10cfe51ac92e8613241a5f3c35a596babc61d32cb1c9cd32b2271c2de94b712bd656633b825b0e0e11ac34d9951b2a221f442988b125ce1af49ca59518d8e1aecb0d594b85f20e6c1d089aca54f13d4346846b097a4a9cc855949936226e44df89b5136e26f427a882e8ac314642b09978b25b097433b99eb06c164a693686ed112e22eac8cc66b10d6209424199590d59532e37394caa477494491d41f182ca03a40f859138ba619fc33156078d121bc430a86ad2c0e17f2c87c25d05de463445491ad06c222bc3ec88b10f9637a41e2934291ff1f2c90588ff32130a0cc80d52905915196a32926cb1fb1c2c27c84690d66222492999490fa94b3602192ccb1db0a44c73c1e10419636632c865109cd1e1e2a385ae800712ec00187870831002e00581188a13039422b85088c0b077c302804708b617bc8f8828924a25c02aded3eb115256f244fc39b113d63469ad82492d095d7e37989c2a18f161c8d598eaa06b40d486383071f250da60bb8368a767188c9ae93e1234a1a7c9e84b15803e4eca113cb152ebd079e0f38226b193192439458c382ee29a2535ca8714d562de2df9110958b13e45625755a6ea5d52497ca411a9224bc69758a9b3ce00a25ebc6ed0dd21bac5eb49f793ee380c4d858a78dda25e2bd1c4f92f455d7ebaf8acaabeb5814afa58a3829a0cd47115661866e388a9f2c10727c905b60b6896b3226299a0b6c16d2cc2273a0b6c16d02f22872c4ec5ef2bd54056781901503223e92bfbc57f0b7266f2b15d62b0396036c039427183d209c49d9c01d06051a9e4298857104a1f2c91084872fee1a9c9d958978c2a3282c3dc69f26b961ce17686ed2ff952560bc98a7292961b64fe868d09ea4c7423588532d8a60cc4188a37147a12f420793e0b0c3011c1248072b0431a44c7f8be2ad17523c0b7982110ad3e66177851702ee5a2c7cc5845a1ce628c87754698f1a51a420658418dc663da562c519158960c68d599a4b037078c109536f85de4dba9f2d3e5031d60261798cccafe7531439653a9885a10849d457d1ad961e347504b838dc61b9c5c14dd5967a2a745a68b271baa2dcabe0c4f909e227e2bdfca2d13c213cc4f957bd8dc61792bd2c2fb33ae1bfa3d2c6f30f495e8e2798adcaf43) (q (ReplayFast.packedGroup 6 0x5c44278809e9d730c7436d4eb5a0a208c483d4eb1848261a2715c49b286506f60de857a883b157cb6c95870839377eb8a81ad13ef517c01448d58a2e4f7a468c69f0e266164a8948cb84c23bd2432d1b12665218e0da9362904f3ae478781911e3d1ee67698f7303223f9a2fed091058241122f8c19d04ed07568a48f07090244c2088c74f02221ca432381ff03a104460ea81650e9e1c3c08881d103fe191c32a86510d3a1cac46581d7344a01a4a2186fd0b5a14fc6ef41ff8e8a06e43a3411183a20fa400c81d502ca1d3c38785f10dfa116c088932d0aa217f496193a7236e0c4cb2f411183aa1d3c2f886fd253a116c60883e9003205941a3870f03ae218c06580e101d2039c2fe874925861d1cc5981b3274e481432386570b5a17bc23d82ad1b2a597cb10811103aa05940eb80e701c21d3c6e881ff1c560a4413c8f27097640da148cf3b097642920ffc5db03aa05940eb80e701c21d3c37e819b11a2597c182962105222194472823703fe1ed43dc87950ef2209c7628f011d623be2413c19131723c922fec1d502ca075c074874f0dfa4a7460881b927e24814d0a81b903aa05940eb874f01c21bf49f8845b274e304490283bd01ce03a40658347022304444fb89c68223075494e874f104e0442148c19b13060a444c5897910e625ea2f8c74f1822059446884590a965d742dd98b326661d149f89455036201a402d80e10c8e195c32a920506b6510439580910b060c4c18f81eb26950756468874f0e1e1c049d585f123da07542a5975d03a24ccc43198b301ce03843a7932b0dfe06c40dc83bd0e8a4fc43238657344a481439585ef0bf907563a7870102ce1ca49da86470d021e34c4787450e8e4ce40dc81d50b8203a406d8eb491a31d3c0e892ad2ae917c63a7870102ce161437f93ab0e1e23543a492c30e8e191c32a86510d421ca439584e1236a48040e893330b7606cc0db80cb01c2510cd1285ad086a36cc2fb852d0a7e633cbaa94bd1b2a23fc2f88dd111a238ae75f84bb1df1374678a84bb1f35234646888e491ff23fcca44d95a1563d5415d911491ab1d3c46a87290c8e51b43a248d591aa07424f2d56f211923563a7870102ce16149d5870f18220ef40da81b103721d149f886470caa194427091b524024ccc03480cb01c2510c114974d0b5a14b499c8fab11aa652447f90ab1eaa0ae483448ffaf7e52bcbe0826113ce279416d92fe91ab2354d0648f39f023c547b28f611ee20534b3048d59b6623944688f088be31d3c8db867b11961c048da81d12ac217c42dd92ad037206ccbae852d3442239446a8efd03224042472cdd11db523566d988d11d8a3afc7708ef31d960cd4bc248d183223fd4806900b1f6208f40a683d51c55232e46591a482231d3c8db867b022217bc37f96cd063e4cba088c74f276a46dc0e8867b0be248bcab081110e02152cbae85bb31661d141de81b10cae17f62c182ad0db20cac1c541118c5636cc0e8819b25a21bec0749145215e44e47808fa31eae40ec2fe843d00560444b88823728a5232e0b285f7063e597a413cdb3276a066c2e9870f0bde218c41390ab1dfa40e47cf91351eaa00ac11b8153087e232a413c8271db63dec85b8191255a3fba431c5512b55209e4328237005e11246d9819b104e218c0a98f511df2232e3b687832e2121968db903f1ed63b3c95681911fc1218e2248db30336209c0a9876d2e661e0c3ca8eb110c65c44a838f09255a3b2a431cf1b03663d72413c19b1d863c547d5971103661e0cb938f608bfb36cc2ed9145215e44e47808f57087a00acb8887830efe1ee44038ea5225a17bc81d823704f21d640ff8305021e4f0c7d1456785b6331213ac6a10b6e66e20bdc63d02f65d9c4df874f14821bb4175951a82f7159c0bd812d0c7a1c344df898d12e2288c982825d0fe6488446192c1148230444fc846b05a209d497f8a33242a28e22b3c17b0c7a0bac4df898d260a09743fa925b0ace2824a4a8a228acf4dd44f3947f14450a464ac8c1112fd05ee31e994b0e9e26fc4c68567148104b631e994b052205ec09685e7937e26342b3d3052442230c431412d82f60a440f6863d0ace209c4608763117a21043f288bf10d621dc43682910d1605ec36986d70db20c540f6863d32960bec17586ed327a2194ceb91f1041e1c0c038806d045a16143b388cb1312261c333992112fe5be44c586150bfa650caec85e50bce5ef4b7484fd09f61af4468812d0ac52196413829111821d8c45d9253117e21ac0bd831903da18f442588650b521d9c34586d30dae1b6418a89871302261428b85a10c660b6c35786131b2a1c0a432c68b10ca25f44c384f9323211a44c2486583da1d9a413c17b052207b431e96250acf1a2c4bc825d0acd05ee148994b02f605f645d949882f705ec4df820b1376199cca581ed052226e436986d70db20c54432817d0d721ba437585e5137a26d430994a30e0626c42c284f5306105f6432820b02f626ec4df8291329648d445f88c110d61d8c413417bb29607b4148820b2dba0c7417586ed02f628cc2e58863117605f44f385a914122354511417d8ce2494c432948b1412288c9b49367142e1af4c9c96ca82f70a44376994b0c7a082cb6e9625117e22ec460886d10d61d8c4138a2902f65f244f1417b91ca0bac3769625117a1f94c9e88bb2306) (ReplayFast.packedGroup 6 0x61c4a0a9549192e193ca0191a51fc13c66a1283289d172cd427c8b3e97d752bc4138bea9c2b0ca419786d7001d380601e8f189bbf0bec1954ca188b20f7ca9c42a38cce353a14ed3cb29ca62520f1c1e310c90a3e14e931483c70a3c0f182a3014e4cca0f1d62903c50a8e3a785b083c70a3c0f1854b28961d3c2d886850545327e0349332854746d425641e38b360a8c9b5828f0e4a152c29f8711193e1a14256865908ea11cc36d81e32d425094963838e83c714fc32c86db0cc21a142a582ad0dea633c0f1804f2e79327e6c2828e97632ec405d4c738e2217548e88bb18636437a219c5d70baa19642198bb09887264c4d189952f2226a25d8c6a12b5a4a5247fd56b28d64e241018791071e0c04aa4489fa95a0ac2413ce8b1d0d0a3e151828e8f7359fcc6c45fd88e25e7a15fc96109f225aa151c1d10b7a1bd4b1486a10b361d3499991b5036a038496084e92df24d6ca29428f8e22161437a86f90e9e0a8c2e993892b2619fc9c0946b0a9e4f441fe82030a0e6254b1488ff0e821cf499992ad03a206cc02d80db01c2529c64f85fd168e0a3c6ef889e851f1a3c147866308c60b6c3dc88271c2a0d24354902f0e0e554c45888b50eca0f3415f82c11c0221f22fec5070bf923feb1486f505464e249e898952b2608242e987112a921504a3593810e9e16742cd85852666074407088ff292a1d341728397113e3f2a47fc74f071e3f9c94e83712c550a8e3a7859d0df2166c37a87112c520a8c3a09333255a07448da81b300d2016c06d80e1176223fc7679177023a4d225d8c7112ad64034c4a822918e655245d882a9289654fc827942f0bfa4e9c7284bb1aad608a42c28f45209e2ec41c185fd1ca20b6c5f5c39b21292ec61148c9f19422d1c63882db0f7238541a48615205e2ec45f58c43177d328611485fc98e712ac63985fd85b617f21fbc0a5014e0fda64bc32b2a2d0a8eb14859d0e220a8c99980e111fe3b3c324865b22ee0c9415648ff855252eca5642a3ac520a8c3eac2db210d0a8eab58c970e7e0e5c37a859b201a6254b14874f0e22161499981d1236a01a402d80e103560ef4114868f071e4d14bce88ff051e0a8cc6786630a4a118c9289801340a60046388e510b9609843ea87fd30a923fea29904f3002405447f9a04992f58a43a68c972abe525264bc74d0dea166c80698952ad658a4388958705424ccc8da806901b655b464b98cf0402150495e8c8c992f6254ab58711240654fcaa48c8da15231ce63882db1c2a55e430a8c97194232346be8c72a1530b6c85455878e9a195c32396292abe0ab2ab7ca5f0c2a2972a9ed1df2a2d3d16aa4970107ba4b1c23a8f44aa2f61e41c755098c92196c1584ecf9d9e4e62a72d80b19ab10bc0138222853f0a3414f8662993f2764199994898e331c466a8c7109e6327aa5dc6490cb60abaa56c16323fe54f405d544b8c9a512aa4ac64731bd1e46939879093b35efcbe084f513b1517e2298434a85b0a3ca16545baa9212aa86fc1632731413e34284ae9e8b50941c74aa183c2084a417ca9b15422a744178a988f2362d401445f18be21aac7a282bb21bd17c63c885f0a0432d1c799cf331653408483a83071ee92c8659084f516513f2e7e5904f0cd268127e5da0527ce19a47e5502f97de13d45e142a5968e1a3c15282db207d3efe93880172ccd2cb616d87918f223eda2f8cf2f1f6e3fa42f88f7496572cdc27a8b3e95570d247df90b9067e413223fcea708fe2cc4595902f165911fe23f84f5177e2ab4ae18bbc88ff2fa45cd8ab1321e2fba152caab054a13d427c8ba6854b2fa45f7847f1759003e152800ea8a71934c2b50f9a10e1aac87c489f85b6227a81fc349074241da44fcb47113e52ba817c615207d018603880612c5a06d4b734f338d5640ba2fec5fd1e654f9e16d889ea77300a493983e6a74f0b6cc0a532db11a1aca8f6d0bb1f0e0c1c814502f81ee40ba827cb5b170e2dd44178b6c9f971ad461e8c25105e311a125d51704960a549ec86da9f835cf4a9f91ec9f67091c0f34f1980823c62555d7a315552d1ec6984f5168d03aeab280ea86670ccc8628fcb066e416a199d04f1f820ccc7d9504f866a0cfc82752ffa5fe10c2983c64f33954bfe2eb9306a5bb0b7452352c18d4213a4272847708654a76388836b0db549c6c0d821323db176436d5169b12e327a7f7cf3b1fde06747de4ec7ae22541c76341bd837a15fa259c45b0f1a12ca80fc23b046a407a3bdc78f0ef65d12023c04700e54516c4f8750a2730cdc1aa512da25a45342209134a25b112c21e9140a15f033406a8f32a0f73ceca948edaa0d30d5c38148f39ba223ca81dd96720761702828c45b07b61e34311843094cb0bec17e94252b8e0f9a288ca650a214116325865d095d40fe99086dd2a1140ee3508c11295940e60f391bf0659402e023900a9e3300ec78c503784f25e82808c0ef026d40369e8842f07c61562805d4250052077c1964fe78e22569a01cc04100713f8602f820e9f470ebc8b44f0d856e0aec7864f73a4a256ea7b8c89d29ca06827b5c03127713d5e0b38f5181b6075a793cf1b1d653c7e00f972e9e371c4438787509e1f11ec29697229e031974325870f0b5e16c42a594429deb31241cc8be68efb110c1ea877c9da7192432c84ac9d9f0c6c05d4ec381aa1d643b6877f0ef2)))) (q (q (ReplayFast.packedGroup 6 0x2fac36c86550cae191c559854b095a0f9ca5092cd10a92ace32a86570c8e12c49b9841707f2215602d8ab32849006e03087d1244a1d142ac8beb0b3a0d6c03087d10b3a156438887450f221b6442a8f53244a2fac2cd86550cae191c9f886ff201e18b42a5805100364f64b1782ae97d701a45f5500f8caa191c258900f26e53d4eb05874890ab1c443e880610e8a15643c8859b244a4fc442a831306321bfc028862d344a2faeab28f5290ab1f4403087490e221d142ac879106d64dd41c747918ca255245f5455983a21f4403095751db61f4403087450caa195c32392250e924fc483385590a4a21540e885070f22647cab09333344a3ab2833c7d100c21d1432887110a82552442a941532ce1d1417d82fd244a141c32a86570e924fc43c8c1b52ac24ccc0488ead00b61e44d12485583a21f4403087450c8e1ca49128749077a141c1c7885521d5418e31585f7063a4f62827d8e70cc540f634291e5031540e622c878d2e02139a810c0610dfd403e2019a2497d71b6c29f8bea9fc359ec0834fdb8dc258723e8d2ad0fa13f562558681276a12bc23984089fa707941114f5f8d563d7a7e1c14b02a23f0a3e8c7d110c93f2e255958f0d0a413c15684732a8a3ab27dec685209e152c25647d18fa207427d6c1911dcd3e7e0c88eea9f3b1a141574f53b3264dca7a2cfdb1f7a1aac7ea4f338d56448a785c685193f099c1564beb8c8e64da3e8c0610fa207fc99985f18caa191c07480e10be10cfe19b833f20ed17c62f8944290ab0e5c1de8b471ca24b8481782db01c70d24bb9405f81c6489c02f88548fa30744ab08edb00c230443e881b925851f463e880610a0e4ccc0db81b900d2534c1148beb193e429a77ed399062e02ea76dc1110b613b3e76d8f0b0d563bf247fcf7b1f5a1aac7cf47d191fe018476781630a9a1f449d5859e9df70c8437f4ecf91fe01843888e8a9d5b452485986ab22ad3a2e0b18ead1d9d3a1e0b1871103fe19447674ddb8db6376c37f4e1185b6388247fc8ff10c9239e7df824f11cd375612793d881bb037442a48ff91fe074200dc0732e0618b400d83032ccd35d63138072904f209c7438fcb212923fe47f806103721d1c32b811118e761c41c848ff836e23fc9994c439f3a3bec0c8900e91ff018402d80690b3a166c388803303fe4b7c08881b90c8e195c32a869d0b620ab404888ff0c5a17bc1058d752a2d23fe37f88ff063e5beca8b49f793ee14fc2a58ed30db50a7618c93d883c712b42d8406180c20742057c4712525018614e86a10b7a01840d5874c80c3018414e81e30b7a46d4b7586a109d255c423c80ae965b5a74a7e44338c2a262a07bc4710d0212ba030c29d00c2059c37a85bd0d421c4407b81d7236a150c035806901b650e437c92c1086652b4c058c732d0a4e62030c5bd2eba46c403040f782ce1bd414e85bd0d42078c0eb91b52c5201ac06d94390df230bc3a684e9258216c417283970c9a602c1c8935b065e17cc5968c4301ee43aa596c391065e16c48758b2d1baa3a2c0bb8ffa993f419c15c8f52992f193c7084b21b4620a9214ec29d10c917b6255802108ea17b2559c475012103de59486ab01ee40f2254c03d1fa50a76aaf829c854b192432c84a8853b0a74152854f0a9a05a4255447f8c921964258429d83c60a74299847e905f2acc194447f854a11fc14e813f236a66543a645f18a9655b214ed55f192e0a9437a93810df2078c14e8329193e2aca14ec6f50df20a9423f8c971e664e04417853f0e22078c99991b503a258a40d88069053a08a487692710be22cb459082db268d20be37a86f9054a325c9c0859b201a62540f18585266646d4b148069042a43e485391ed2f1e20ba799c74d1e66152c8da959a9e674dcc074956c9b4b4e8c3a64c978dea1d3c37c81e30e220e44b058c9688ff4ab423f4c71a4a2418c9dc4b2b8dae4f924fbd56b28b5050eb8a81428beb58d4b8a89f688ff11fc38881e30dea1be43a78741192e46d4b1482db210517c69388f332f26268223fc4ef054a170438881e30dea1be43a78741192e4e04296933301b658a40d9806900b6038423f853f0a964d3c55993d9165617c42fa8b2d9ece2ca435580f696574b1c6d2837c88ff4ccc0708069054a17040d9962909de1c440f186f50df21d3c3a08c972702166cab584ab2b1e40341f4954930e262545598b2d08fd2ace559832e8beb4e9c59542a583c653a4152854d1e8a078c37a86f90b3a1d3c152854f0a9a31c42fa960b072117d628387110e9a194476782e10be931c60f186f5054a15347f0854f0e82141c37c86f50e2258a42fad0eb2d3652b42fa8c7126223f9e85f83c5210d3f86283871117623a64170969a9f970b0482342a58e9e16c41528f45ac521f52646c2db214d0a963a781e30722582c37c874f03c60e541c882f906560a9417085070dea1c443a695850c8e1944a0a95490a7e46948f8933301b63232152d2ad0e9e16c41524c978722325c32d9870854b58a464f81e30dea1be43a787410b820a94388956b192e166c80698951e8a1d0428390391f964cca7a2c7112ad6325c2cd900d312a141c2ce85851e8a090c106801b00e63f2e06d8beb21d53d16283902123da20bcbc79082854b1c44ab58c970a0e50bcb1a837d2e2a0964137933300b61e4415290ea992f0e441ca82f933aa) (q (ReplayFast.packedGroup 6 0x7440d582910bd9000e00181d083cf503c38e400381fa16b4001803901fa059c2d781d7344a036c06580692abe46d408887270e1e066c77d86fb0aba11ec2b98f051ba206cc2b791f91c02089ca5e8d9503ce23cc0168fc31f3623947bd8eb52eb213ec3b687590ef21e54762422788f60a742fb848f0d46198c1b782711d9623947bd82dd044d3b2e83d994b1de53afe17f82fb0715374601c85730bdb1bec810457381fa16bc77d85ed2abe059c0eb80db033611ec0dc91b50ae517b6088870f0ad649a2001c0fd0b5a03f401c81670bda07440cd81d701b6032caaf91b50e1e189c37d92fd0bf23bec230855d08f6000c77c962b0ade47e47f797d307a63e6cd0688e51ef637447928f651f6243f47654dd19d7e3d847c08f151ba2628a7cdc2db20f53bce7cb8f4f1fa243f47794ef98bda059c23d80fd03a2066c0eb80db2abe46d4088870f1df606e4934856b0ae7685483182db11c915c621e80b0800717b401c816708f603f40e8819b03ae036caaf91b50e1e1bec97e85f91df615b42b8857303621b6c7f797d307a668548319a0d11ca3dec77c8ebf1e2a000c7cd4ef9878a3fd275fc1911df23afc001c43d00053dee7cb8ef30322401a472c8e51ef53bb68008eed03223e427f7d59b2b5d192e325865d09593d7e2dd93f09eaf05dc46a4f5587aa10ec20d4f45b19e005a75ac23d1d693b1644e8fb12d023b1277dcb210b5d2fae0c8901c8bdb16bc07e4039a36a03f42ca85ad0072454c2b890ae852306b42f64039a2a600e4aaf8ece8073454c7af90af225a3d1407e8f571df623fc2ae8beb007242ac14890a51e760b5c0cd85ed1fdd0b5e44e80090f3500e68a98beb1ebe42bc89680fd1df623fc7a2814b007a3d5c23d802d1eaa00e48a691410976140416b876c8073454c5f580fd1df623fc0a5802d0aba1aac11f91352ab200e43bc879b2e8a227480e819b0bd93d7e8a9856f215d3d567af8f549df73becb2b45ed8ad217b28abc4712529454e07e873b8e4a1cea88ac2db1bd93a1ea208e869943150465050d18e1661fa853c30526dd2426336890888fb19ac23e50458cd2656a117c22f2a5540460a5959c80bf038402f47b98f723f8223bc14b202109d623b82748c570934b5142098c5608227eac47727f50f96347980e86eb0dd41f24fcb8b725922799c02d28513a7e3498e9e9def1b84a704881874222022f5c7130bd53a2e66e84f3194d37ee7999114965b0a840f545eda222062a1efc4e522ee13a402493548247175421840fd83a203f48da86f90df63ab207ed55f0b2a0f7c07e8eaf1d1503f61ef86f50bda048cb4e80fc8953010425445ed8e1e0f7c2f698c929f92c8638794fc8bdb1c3c09183df0dea2cb2091c45d0246551a23fc6530cba13b2091c59507be17b423f80fd82c653d409180fd21a124ee38e86df31b917b62ca870f29fa11fed18847e84af07940f0825687bf16541ef85ed017a16640eb45eda36a0f7c2dc8dfb096a066c2ae84e50ae624ea1efd1b51bf6455c77b8fd51bf646d48ab85970bda4114590958f09563f2c2cc81d718e60e5402d81b903620f7a7ead1571bf646d47ea84ab1def45242ac89d89bf7455c6fd91b51dee3d5c782c5b909ca15cc0e54ef7a36a3c6c6fd85b922ae06d40d884e5009215ac9a7836b1dee1d4439f84e926aa0e3a77bc1b509ca012478d81b1269e0dac3a783c09bf73d5c6fd4eb1a21e429c1e290ca9bf7558c37a8dfb0366454a6fdd33300d24af4ab186f522ae066c0e5856f258e3ac46fd8c4300c23c1425d81911ded4b1e96389d919194b1eab6860b21f14af60dc86f52ac6454e8a390b10d56454a934d2690db54a76ced931ca4e31bb44c9526986d60f021efc3df06561b64a91942492773c1c7d48f5b1fae24ec44e507ba1560a4483d523d8c0e4c2a0c7c70f070e063a8ddc223104d45de2728fe12619455e0d6912385b642c27f0c6590ca213a20c7cfe1031d447e2dc84e4a2231c4ca4050fd913a1e5c3bb82d331713b4615c8ed0a1f308a4413477b81aa1dea868c32517625054325865f348d42be8a59567216d42a636986d71761419e1698b0ea0c73d74a948f089fab4ed422c8fd5311d408689090d1078a42da80bd11d219e0f14859500f8be250e2781d1471e0612048974fa7a46a48f46cd4f538bae175432c865123753c8e888911f212d3ac6b149333236a557c0658dfb1d6201826fdcdfb18853ac601d95070f06310c78281911d623b7a782cf790d563e9a758c02d032205447588f049e27557c80a4efda11243f435590ec9d7b0cbc09683288acb1bac39992690ac93a1e9ad822b05f60c9a0f4c017060607a41554dfb9fda1aac80b42098412564a44fd5b50d651f46333866d131110ce21989888a8720bc10a40619e263af40c88f2280bf5a4caca401b83a21f44030801b0a865bd40b1805f05c21d1432886570c8e1c445d8889e81bb010c06e4543aabe1f44030874500363a1ca4a86510c8e4fc43888dfb29fa153c2a186db20c668949994dfb8fa201843a2801b0ca2058c3888efd204136f61c8838f05420caa00dd55f00352fae06980d521552ace06990ae8f2337ec1c743dfb19e0f7c3c848558cd236f23c8d5450dfd156680c8fa903223c1a00dc8650fa201843a293f1244a517c3a487110b3a15643c8801b05f221540d5818a90ab) (ReplayFast.packedGroup 6 0x406e5188a2d13c211f44c346c985de1b22803d3bd24b61a2c460926d17414016c018ad0a003161c9d64ff38d1663ba7f1c6690d1654627d5c2711ab53dbe33b95189e8b0e7c94b88bb23061d74c964b2186b22c82790c26700513c7610099d28f0301fca8380f30f013c46bf581c328093bc68028f9503223bc2786c64b2b36607a784d01b1e1206447d54ed1814a31c275dcf93200606447774eb7af82279a755c3a9263245ca6fccca701362c3a64fccb509e2339a54bca97193e0adc15d8eb6993f3b4475d4a97952e064464f82b705763c7264fcf2105723f8a54bcf0d1ede0ae478848db860e09e454b46378a2e18da2c9cc4f073e356a2b9d13f22b217ec839430386063d1464f4539887a110c89243d987b215cc29c98c90dea59ec00c85d30bb21664b14955f03ae46d40348225041e3aac7198d8d1d32384c46d8df887b3166429c86490cb2165c2ca859307b216b273dd7591cf515ce2ca85390b5e59d40e885bb0a7216542d7967503a219443a286f50e9a1b5436b86cf0baa17642eb8597045646d40da81b122ee15ca408d22110213fbe021804909c93ec66849791179514e6b1485389c032c7c632964d1805179e1cc8c028a7314e470085e70222000c2ca8d031a6e1c2c28b8d5903a21b7c2dd83bd05ca56143438bed1aa60e84378821d0e3617349bc88b116f6482c1c18157161538062f381110b2a000c2c28e011a2233e42e3885d1f2f494c3ae8f569c0314e42f380030b0a0744b0a8e01256e4d846724e019c02351a465c3bd316514e62f3811103a2165400185391a2230c467c9799128914e62f380030b0a4d1446596e12e321bd437c839729463e5c7d886df292e22c445788a9241621dc41e91ad1fa2145c29c853502160fa47ea8fef30ba4c5c4df4fefae320e5c35085bb123e2e8435a94630d2a1bc410e82eb02ae18048e7832b158e103c294820131513ec69a28c631a8e30046b4851705e64c5c6f687f126a6518ca3586e31ac93e5e9a28f970dbe525c45788a9235a3ec428b8fef2dca4c5c5974fef9742513435a48cb9196525c454928d235a3f4498e89f91846474c5e04fd1988a4c5c5f148cb947e318c6a38ce52e9e05dc4654fb1988a5b945b94fa5adca4b1498e4f9798c62e2c6008d690692380a7bfc75d28b13de633a84f111553d86a4e8bc6876b33cc1da8a789eaf1c74588871a9e5b1b845b045378dda14da78ac67911013bee38486e927624a92722d3db073e5264ced88bb0b421d747224ecb874a2e62745c39b32a92c861ab8072916f495492b871a8fbb45848cf45e78b2a000c2c285e70ea21be43928b21116e0e143ee9485171a300c1a48f7e916f07442ca8003116e28b46278d031f2e356a45bc5e70b2a1d4459087250dea000c2c288b71d163b2c77d83890006161478a839f1eae2c0c79694a3304221e2796cccf232e4a0a78ac5851ec13b2e2c28ecb13a53a2e2ca80030b0a3a2c77dcc311d97171c1cf8f149d17000c2ca8e8b1d960e7c7ab8b7302263e4c0dc8fa49d972d0c62299030b723cb2745ca091df6274a45bc5e70ea2165459087250df2000c5208c651a9205dc45b83891d1522de5209485171a3fcc7bc82ef078a5a5a2f3c1d11d9622dc2ca80030b0a179c1c287dd8fba2d8c5e58f9b869259a23eecf9b145a34dc5bd8bed0a2e1b9c08987dc9f37171c3b18f9987524682779cef9137d179e2ca80030b0a179c68197a71e49179e00185950e1e53f47799767060a16142f38a2d189e3e5e69b8bed073e05dc28b98088bcf3d841cf8f971eae179a7cbd95317c63d9634c98fe8bcf0e7c2f34f61988a2e842e385170dda4fac42d4ef38b2a000c7798a09186233e4782c489073e05f2779c0031de60e7c77d8f5716e6044c7cb81b91f553bee1cf8a23134e4d5c4df4ef393a62d0c6228f2d022616e47d54ecb8006352400185951a26290445b85850a2e3b2c1c29485171a300c37387dd8fba5372765c5950006344c52088b718ca3e640bb8b8d2ece3a2ea6d8b1e916f000c2ca8f61116e344467c8d959796487c93648b780063d8445b8d5917da1b7c37694ec916f161400185951ec222dc2d78f051df6549c8aa48b7916e36547798e8b14f6460450448b78b5e3b2c45b85b922a93d862ca80030b0a356c6b78e011a253cb628b8b4318461b9c34b987317413c962e38f158ec64682782d4971152458495b926d17c53bee6b78d111a8e2e2c6008ef9874a4d5a779cd950dbe3bcca088d369de73bcc745839f1df53bce6ad8c6531262a526caca931ab2344463198931a8d22de45b8d13197a30c467c846b27b6676c2d048b79df222dc6ca839f0a2e3bcc61148b79df21b7c77d8c45199e525c34b9537116d3be677c8d489df7459c0be4ef98a2e339c779d619292d3b2e6b78d1118c6351c28b99db0b42190c31c921d18013b16089968a9d6b0a645f64e8b9862313c700d40f292d37460f685f29b2b31141d88be291e70ea41cd89d691d35d9c170448f891e12ba39dc4711f7917b632e981e8ae71834474427184e23a2c27a8c788adf37b46714003aac2000a247c47330450a7632a8647095e566c2a585ae852319a492095b681fb19a48eb95b6800703f439d8003052246d44914291800600e6b2e9a3503ad000e01c86f50b2a000a138c4f91d15089e99d82b705763cb2001c0030072))) (q (ReplayFast.packedGroup 6 0x1bec37c81670c121c4c05d816b248e213c80796c324ea1cac1bb8728909f42bc68f8d5b19b234dc375851908d6213c8b94609816e1bec37c9629236a42bc2c9ca2d1a3e18246ad4211a1c243bc880908d0d56164a05bc0b715ea4ccc8d8805b2abe46d41de9629036206ac0dc81b515a63d4cb0296c3201e084437a91f5169e16c42a18f5b057241ba5a7c71329be1cac39490df06d614fc9a74211a36a5b0c7a986ff266646c402d80692abe1c4cb14821117623a0c70642118e265004a7b821095a702dc0da81b9035658a457a83bd236a557c999805b236201a40358713169e36b45eb86f515a60dac5d88f070db614fc7894bd797ae1bfa6d6cdad1c6a0ae4a224bd78e26388c5d88bd69c471d44389940129ee437c10890ed0e424054bdf4b4f816e06d40dc9629236a557c5a790b71eba1bfc15c907323ea5b5c9ad9a151e16687c56e4b4f816e2bd48da955f1da60ef43898b4f0ea12bd68da80b7037206d457a801b145a347c6278bed262e1fd492d8d3702ee1464bf09979194655c466c45438b6242ca108c75122ce14fc2a593af1f8208442a14bd79d062f5a5a7d3332362557c0d581b92bfa16a45d88bd695eb0f0405b4ad3a4ea1c3c57a92fd0e5a52ac29f854d21762b4a57ac62d236e49d205bd1b5016d159636d95490a7e12c2063c651018e13b21bbc53f222102ee2b2865b0175050e88d90b1078a433205dc7130aca1b5c1c040b7a666036c03580bb028602dcac292c0816f2bd499980bb02863d4c8d8805b00d201acaaf962902ce1bd478d9145016e15940b5818706ee0dc45d88725070e55244fb8f03169e329c5d683b71e451596ad3962a816f050c99991452c523c6c0b386f5017658142078f5301b601a4035955f0b0a02dcb15812b0aca3bf45d8872517af405478345659a3e356c34c856482874ccc8d880bb0286006c3a681111a3e33646ac85f122b2662469b4b4f945a34dc65194c91615050e0a18af5817658a48104ad3a1da40b48a94143a66646c402d80692abe58a405d81671e361d4457a8143030e491c1bb838506e21c941c38bb12a9227dc7818ca719462eb45699797169d0dde37a95fd2c6a49cca0a86db23be0ddc5eb849f109642ec2a14bd7abfa1c842a582af17ad050e3a8933300d201ac05d81672c56050c1c287252c8e38367898f0695eb02ec57a93332c521bd406d8e7f2e1a5d64791932719b12f5eb928543a05a150a57ad333017601a40b3806b2c563c6c73d95a68c13313c4a48d368bdb31446298bd7188102de27284531ea639fc05b8c610c1213a432685ec90e7194c32e84e8817746d405d44d59fee3e0c0c88ee2817702ec37a84d5035a2bd400d85bd2586534c68f8cd9189e2fb44398d5295eb4ccc05d86f5019613540d681b7036616fc25a90e121863ffc7e498a31e8d02ee99991b10176006c2de81111a6e347c6ac8cd93312456433793811a990f9e7f390da817706cc0db81ad09aa58a4aaf933300d246c42df86ff00b64514afe80bb2e2a58d41be94f306f6468c2fa94012b42088c933864f05f2152c1f384292f6a5c948a08fc31ece388ca6382db1c1a45a205dd333236257f4b148f1b0f72016c034955f203a1cbc24f884b0c8e40e405d454395ea2c3a05dd01b0a86406405d45438a86403280ecf1b0a9a14fc9a79019aeb24f047e1500d865e3d9c46d94c71c46420c80e86ab073e3b3c7f44ff1a676426a7e1d05320fa0ae479f4f7da4ce4ee276ed66f1aad388e86083c5211537ee76e8f7d03223fc226ad1b509a91c9e36e8d3289ab13548068e831c46135480681ad036e16fc3dc93332abe3c048d8853f1f861c9c78386ff0db637ec02d94bd33aa0be4180836f2ea6544cd124fc38a9616c42388fbd192e31ca767cd3b02ee314a5ebcbd7253537eebac8f7a97d737ec84d48ff91fe2fac7674e2389aa153443244d5836e40347e184d51c463c6c5d84fc38f7216fa711d629202d13568069629036e388c99986f500d216fc78d91450e46135487c4f0794622d0451644d5adf21a7c30584d51fa647ca711d00d0b7e557c0d681b7036612d47d48f5b1e0e3f5c8679019223a3f0c19a8e22a01b06b400d85bd2666557c8d8900d0222152c2d88d591a3e34dc66c99792b36325c92d81ff18e622cc37a938926423532806c1ad036e403438881672666016c8d88bb1215204449a4811d2a7949562de801b0b0a4952806c5bd035a06dcb14900ca4ab4b0c68f8d3719b2354c2b0c6ef082a1582806c01b266601ac8d88a2d19b24034749806124830aecbf34e23819a388a8ebc6d534920062769c01907d23b4a8cbd403070142ee2a183150429420e84190d7078a42ea46dc8db20f9409ea5d8eb905513b3636b86d515a9236e77190b9230e3e0c46d90269d8301bcb2c4dc99d8237247665181ab2e0df41378c70a0af116cc304f43a1123d0c15c9056a2cf1cbc3a851598cd251ca852d0a52cd9454e56997a3161502a669c8d2118a22fbc0bb80a8a29b0c44c3e8718a28328c44dc966528ca28aa205c40d081601c4b6a513581ca5cb49ff848c9d6f276475b512d83d21b6a892c6eb0dda26d287ec6690cda263a64fc271193d42ae5b2858716dd429622b845107cd41ee37586ed17a52bd65858afd15ea5dc45695063945a2684bcb89b8a037406c4e7501d989e312c59f95fb1581) (q (ReplayFast.packedGroup 6 0x2ec69d8b0f16fe356c16e84ff1a0e044c1708bf10de60bb41a4830d1b6e59e470c44ff961e356c16e8b7f17e21bcc176834904b60e843e3868f0fce354410e93810c46355a05dcb7f070e09a4afe837f1a76341ca778bf105d6044c6dd86f301750ff62ef80a91a460c2404b83fd161e356c16e8b7f09fe341cb4a811305c257da27fc5df0152348c184809707fa2c3c6ad82dd2bfa16a41b682e1212a0e845f843fd9a762dfc1c395fd1a0e5a545f881131b761bcc17680ba812f177c05b83fd0c7e025c587825b1aba19dc6ad90672b6e22c43e5886b050651bc04981ed11c9025e2ef8d2301520c241fe863f030e06140b58d3b1aba2c3c33b847b1286066c6ad95b71fce662445888a920ce1f2c905886b251a589c321863905061acc3578097089613fc309883523261dfc76e97110d3e0b1c10b860c91cb2c3c1688d5d1ab61d44170970513ca239430983210e0918fe2ef8d5d07fa2c3c33b83091a462dfc69d851928e222a4946997919ba18fc6538d5a8c7f18fc5f886f3231d329e2388d5d161e19dca3888b10f96419cbdc934328de024c6a881ed0cfa01442d78d0709620fa49eb43fd8bbe35741848d2301521c4c134868507fa2dfc9778d511a7619bc36e8719116222a4435928d32f233748f18d5b2f16355a1fec3090d0a02a413485df1a461c4c69d8bf10de614646ae8d5b0cd23f9c8c791e332210c262ef8d23015202dc816830907fa34ec3858ca708d237e46ad8b0f05ba0b8471b939087fb40b405485df1ab602dc6918309161e0b746fc8ca71a7611a438583fd0e4a388a1fecd5b161e0b741708e1d27210c2669d8519059e250c1c386830e5e2fc42d686f306122dfc17c97eb232a061c1008dda861309a45f88d3b194e356c33589430e260d2418494f32b2e0dfc1cb830105b60f2440087ff10d61f94c4493011f560874a898d56861309a45f882ed0e16329c4a1816b030a061cbed97e103da21443ec8d8906123544085978724e600a41fe8556a05b177c69d8ca71a4635746ad866b0e3a22a49469368a04b11ac9119978a043348469c97e919b5407634c8d92915b0d244564ca396fa2fbca6e8d04922f100cbda45df8152177c48b8b411a3e1bac1c286990e6622ec46192530eca0ea469b851926ce328cafe8d03291a05acbf5901ba2be2c2a807c44b1c4203448b795069bb749cca0a4d1d917a22ecc5f93ec986b1a2cbba491796822dec7cd8bec922b184cbde45df8bbe347c69095b71152458493d8bd28bbf1bac2ef8b411ab22c2c33b8d370a324faccf2483990a6214443b8d891a9e4e049fa861331c9177e05485df1e220e0c3a890fe8bbf41ec34c85df253635645f7977516f9177e34c8ddb1a6d02ee1a4830c815302a462985df185630d428a86eb122a245c627868b18821ccc92788bf117a230c9de920b10d621043b286430c6611acbac82db311262441628e21079e112c11a80d1259220e2054c5df1a3a356c05b80a901762c3c16e964d17e102ee6838d232a0602ec1c48bf10de6407205dcd071a46540c5bf86e70175347668e839f201d3476375839f1a3902ee177870d2ef25b9480d83470fe2199c05d8d512bce355a80ecbf107320bcc38683c11d160b6c3d48e490fe237b41a388991aae1b8caf38d50a0375de4bec99de9d1f19ac7474e9f882a3a7a2efc5df189e2d04629501982ee5fa2721c51932491e463c8872c8bbf02a438680b72032348c6ad8bf105e61bcc1cc901b1d9e34ecc1c85190fe61fc43fa8e4310d6496c65395fd0b52573c1c48d51161e172c3b388992c4e177c31c95f2a03740645f8839916fe0d247679568a03341ecb318d1ca01f41ec68f8bd31a2e48d48c291d29a3b1a6491988bb230660f4a8d817731f11c9e98b8bba8bdb085c3b04299a6421c6433b8988815302a46298d5d17e23b3c69d91bd23a502a614c80a9189e1a2c2f640a9853234740548d5910f21a4494d8d3681530a640548d1d0d1636d43994299816e0a646278c3518a263ac45d875d201e4c846254299816e1c9c6ac8bed05321b748078d4c8e4f02dc80780a920f61c9a807c6231d2902a65f783b101514036d12862d23aa117c2724f2d8dbe3cb25bcc6e10dba2de27f3cd5d1af233727aed5d314511d2e2de91450e953d4e1d08b9a9e472fbc6f68d549e37513c8e94f0b8dce1b2277ec5a9143a364c4f04e7ba2ea287271ac2eb1d15388ea7482e11db1383637982f31131347637586e91a39376e5b8977517b92f5e1c394f2969f0e5c57ad9a511861d94c0147278d3219a494d872727dd2b4e0b598ee91ff0e7cb38928a909f16a407b4609871e0e4417d820106550a1ea8e89f28423153487d40bb8b9a226491586e91a4502de05b83470df202ec00d81ff0d3a354c10883bd189e380c5f64211816e1be405d92550e9102ee05b86fb0df258a48da80bb072e06e410890af1a3e356c66c8d370dd60a1a108c0bb2666036c0dc91b5236202dc37d86f900d23d4c80796c324ea1cac394870f0a7e376a05dd3332362036c02d80692abe58a48da80b70df61be405d81ad0b7e1ee4108837786ee164e36c9196842308442c9870f0c122ec447f8f068c134dd439694ab0a9a23fc80d421184221cec2d88ead0b2508461c8821086ef0ddc36b902486ef505499740bba66646c406d805b00d201acb1491b5016e) (ReplayFast.packedGroup 6 0x1a9a472c6970e3d225e31193dc911f173477d471f82ee11ac38f4839abd21acc049846332d120d6cb8988888471a7c21193c68f8f09841cd8e108eff5f54a34477396421c023b8c4ef01f91d8637585192b791c9eb559a268e3f676cce788fe8d631fcc7454285850a474a354d18323a517b68e98c0289730e7c435920b04c20b6cc44993509723882295c20b34310a169629018816f1b7c36e8c2c812f025c05d80b70b7a1a8414282e5139d0a162de8c2f145a26e4142830da22a28aa142c6a10d5102de05d8a11012e02dc29589f3050a0c3438f8a2a861b0ef41864285945a27cc3588a2b145e19a450e846b0a321c2c1de88e32926280c4dc82850dc21b744d08a2905f265b48cb940302d6061c2d3927310a6081443b85ed03d50a1620a86ef0e3222c44578877108248ac14287608d6327cc50e8a2f145a19a41de949314061a344dc86b10dc21b744d08a29280a4fd44c397bf05ba03f2358c3a105b619a493f87188a5702ec4f98a11012e02dc3588a2b0a561c7e3a786fd143a184c184c309114d1ac605d89f3145a1a344e7870d1422025c05b869d13721bcc17982610d521c7c50e851908d61ac4501945d1452172c33387728d6327cc2358a2d05b60984346870d26ea2784bdf866b0dfa184c31186b12b9a28a238fc74f012d1aa62798a2e8a5702ec50e8a2d13e628446bc8a2e89e70e6c4a544c191f2156a257cd35241a2f7205dc097022202ea1fec88b31210f8e12c83e4867712e4358430d8e9e4b0a184d2e932f10af68049828850f1c9c60f42478cfa245a05dc09707fa0ef4b0a80bb050e356469b8d0319b2091c98e4287812e0ff405d9615050e0c246908d391a0a336c6aa868d263a11ac20a8853098220c443b84bd0ec2229c35482bd21a10c261fe80bb050e025cb0a83bd016e19a41849405067656dc186949311622eec66b8add2416613219dc7071a2e33cc6658d3517ba2bf428a86df292e1a342e686ef2c2622c445487710c2621dc3818761068e0cecaed43098cd2025cb0a8f2d0e3222bc45487d9251a0c241f18669061a53745e9961d17750f8e67994dd17b90a1e04b85af2c2a0ef42ea869d050e34e46828cdb0d1a4c74429885110d63a3c3ec8ca519460be4a029415161a19b416e95f30d66184c277989527a20f8c983852b030a0e02143c097077a17542d796150cd20a1c17c9405282a56dc18688b111521b7c3e5928d09e65234903931d22d605ac6378add0c86118c31c838105ba4ae4141864f09de024c25744f3812e0ef434e95b7116221ac36f85d50b5e585438880b719962bf43468e8f2be64ae464a861309de1c0cc4a973527a20f8c87293070a56061463942879e5a1c64143830d115e22a43ec928d29ba2f7498e8bba81770ff404b9615077a02ec68f8d591a6e3364cbc8247a4b622cca2c888516f6501458540bb87fa025cb0a83bd017634e45f78cdb0e1611ac1238d5509e62df4a028b0d0cda2202279c0972c2a336c69084150de634e4385851905da4b9c429883910623a346524247812e58545f78941077a175434e824705f25014a0a8b0d232e05ac81084f310a5091e04b869d1a422fbc3798d390e161464b0a8cdb16fa0bb4973885310723a3c65240bb87fa025cb0a80b70176025c1de8247280a0be434e9a0723a2144c8cb816b2b6e22c4454928d0b462f7457e84f38742604a123c0972c2a02dc12380bb8d1e02ea089c349291102ee16d86692b6e03f445888b510d61d94c48861301761c0c1a383c90742044a123c0972c2a02dc33482470c26188c70b8b79050d091e38198953016685c1238cd48177184c6658d3509e6185405d463fa22a34021fec3fd1ab2314469c8177012e02dc5f782f323a60e643f987f524b64084350826105b61ea479183472bce0a8e15183e48bbf1c64454928d02ee16942d186430d961c7a1fec0b707fa313c334871d116222d443587651ea6578227fc11d02110ff64a3894d1a6d0c366758cf3331232ea184d8ad16c10b3e1a48ef6850f2da45b8961d16ad044e5e99989177502ee6999381192902a6237846d0021025e05d8097146228443758a2d0d1602a450e87330a32044c45f8987241621ac48486130752229410b89b9309a28acb7c82868153025c0548a2d14621a2c05d8a111342287416786eb0e6622ec28c870913720bb444b8a2920923bf468e8a02859f418c4c340bb812e273c5088a31033628b41cf8a1d0a321bac91a88bb24a622fc435920b111e65e42d086430c6611a416d9889201e6242054c0bb0152025c5178a3114221bac516868b143a63ac9f48d93117e22ec50189e110d61d7408989872be64c847ae411395a65faa05dc097145e284451889cf01763d144c340bb812e273c0548a2f142228c450e839f33b64a5ccd393691176280c4f0875d23223db2054c097145e26843708097146239ec50840978152177c4a18d23012e02ec17c83851a761c2c6ad82db0d1e044cbf5837f2b2e2c3c17082590cae09bccec8bf10cda38740009025208200a466e821d1aae10a430841138bbe02a405d8097070a0c24afe8d5b1a46540c6838d3b02d606140c3990703da044c5878e850f8a4a342d1411383da34ec167894325de08041038d510052088c5f886670dc65ab46ab94150b460f8c429860f10da245205dc5df01520c2404b83fd1a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc04b8d4b12020e544818cb726d2215c3b28c052f8645f2481c2691a961c4c342890319d2478c6b78d6d0dde1f8460249039af613d46b74901815e20cc1c7890128b222a48d6838f0ea25b94ab08e0b18c924066a58c6702ee1d4487f81ad1ffd20ce05789e5120220cc4818761169a52e4454916124da2c9a481cb5316ea4da492d88c124da2cc2480c9e5015e2db45b3921f16ed20ce4f289010ec220cc5b949018dd602bc04b89e516ea14649f5885b0b8e1724224858b16ea2e7c375851927d61fec23d8b311202240c1d29669069a0f3406b8b41259d2dde9368b24961b162c2e349e5815e2794586945916df22a45aed161336d2c365a08d2c93cb02bc7cd86eb0d321ccc45d875d28b22d04600492fa05e3002401c80329e5217e5a08bca900706e487f40af815e02ea14dc6f105351ffe0d681b917ad017602d805c891306447d0429b8d2a27920bac4f11af505ce93683a5233902be24480af16de2e345bb8d7d090e2d745aa868f05b605cc553866d158a13bc59983a122be200440187cb0ec655cc2e38093109e42aa0b9c489015e2e340b98b7716de121c5aa8d7d16ba0b6c34786810e1e0e1c13495fd1666478c85583a11712171c10e886110ba482c92982c50c862232057c489015e34bc6a48175196a4da442b8765180609c61a483a1079505d624480af1a5e05cc42f8d132bfa16a41c397c705c242c460181b907424252057c48902ea02bc649866b09f25eecd0240af891205d40b982db17b60bb41a483a107a21ffc40187d90ec64bd42e48cf109de13d4afe85a919920e1c05796a482eb12240ba829b0e1614641388487176e0b6c379834907420f445bd87ff0d3e1f946d48cab161a4c02243c4f91afd0a6e64e866b09f20a6a0bac48902e61a0442f8175090e5f1c170892f2bfa16a48588c2f255a06dc0dc99d5172f08ac413492f95e22f3c347866d04b61bcc17683490fc20e84aa887e71a1e184c10b96f8890f1a04387838704d257f48f18bcf1a1e2b743f041758b7e05d4afe85a905b60e1caf8429bb0d66812138c271090e0a6a244c489125e2d045b5492f891205cc3758b4116e614649f587fb10b6171c2c38b630d320ea48af8d9315462d441c395fc891324bc5a0848896e30b743368ac4929313e4562492f90be3e6c5a0892f12912ce6952866492933e6c5f1901d176524be375817317c614649f587fb179657f41c38909156912267cd8bd882e705cc2448b6f187e346c0bb892e891305cc2448c3b1e0a3462244c1730d16252459d8b67091222ec39c494982e64f9c4a447dd89ea172442e885b24a61f7256fd43325a924be4978bda92933e6c5cb491d89124a1214dc5070b7e09c48a5417382e60a6c5a28b7702ee5a1c2fec857244260fa14dc29b12922d045a1429b96822dca0b9c173053617f46328c17194e246e27c92768bfb24740bb8489125e2174b7e85c8890f141c2df8d5c85373e6c66a8b41174105ce243868302e6246c6328c491afa217c6138c330b5257f42fe868f05b6316c3338ac509de5ffc14d90b10372560c84a4ac5a65a172248ed3e71a91246e9f38d4902ee24bc601417590be33f46898d7d197d05ce24387090dd62b142d495fd19aa2b7c2fe8b41188a246c48e83a918ae14648d094990d3263c475585cb0dca4faca7d8763117a4ef40b9817506a60d4444c87fb0b8e11b417898fb07992b7e5a08c23173e3112562cadf158a335a56fcf9b12920e7cb5f8bc6925f0e641a495688d4f13d45d344878716121c35395fd125e2d145bb8b6521566282497c6eb125e2cf459c85190b0e2b5e9f59312925f25241cf941916bd1a9e4978b8d168a2ddc55386a716a924be49789491686345c59a492f96e6345c5a644878716121cafe892f15ae217c6194ad785de217c67e8c6f15e1217e79c858710bd24be375892f158a30c46228f390a2a2b7a562cf9b31d622f441e8f39172924be4a4839f1b826694b5f88bb33e22b9a243cad7192a121c6328acb158a3122243c2ef090e2c7c12e892e890f13e433585c910c22174412886b09122dc458384870c7248c264acc1715b2325464e4ad79f362b5c68b8ba11b831bac4a4839f160667cc39b4d17961263aa56bcf9b0dd6370456b8c131a2e32626e0d8eb11861d945c88949073e40126dbcdb718d613e46624db789ea535a6aed1470e4a43b26abc4f5218d354633484f5115531d663a9409199d20461d9881132a934d630990449a47347c690c4f13281347e28385b1228d347628c93649a2f097417781770fde0d9a66bc6eb19ae14649f58cd510763ce46184cd79b82311266ac6eb1b81329e8b0928d2e0e305a617c713185d32969c095ff015d30be2ea869f30b230ba2fec40300a20a842fe4ca3a8122d4264ac2ef18df09740bb8367258a5a1a5b8cb71160d30be8f1836f28061b6a200c629080130b6133820328f52ffe00f801d048e049a5e9c2d115ad2df61688af896f732c465a8bb70fc22d525bcc2db16052dc604d8c9c96d302cc7104b0d842e5f3a3f0c34905b60e8410e83c90fc24c0256ec6ef0de62ffa569c39505c25f1c84649e5843a0e8417683490fcd252e5b7811317b5250ecd78be702262dda4a0c21d238d245e1d0869502ad245633b921a92130ea48af48ff910a56dc58148f98cee6622353c66d04ba05dc72184690136) (q (ReplayFast.packedGroup 6 0x194456e838f015e069c54d8b52815f66342d783e680fb0d4c04b807d018e02bc1b885b104e20e3c1de911d082e55f45a644178b7a141c419914886e3031c03e80af04e20e3c1de83712afa2d34890437184e20e3c05783bd018e06b42539865120109c603e80c7015e09c4abe937b169a2dac5978b7316860bcc6fa4271812e01f406380af0b7a06b40dc94d3128643847ff839902ee2c9a0a1c2690d065254a258662818f02bc3a780bb00fa02bc0a1838f077a031c138989f1066347a0a1c0c704e216c487b40c7815e09c4063838f077a0e5434296152ac2105c1b885af30ca050a1b8c18706e20ef43a686510caa013c02e95850d0a09a4388911130ca08a42484417877a1d3432886552b0a1c4454d986507e2072c2458416818f031c13880af0356561402781a92ac215961148f42894b58dc79743e19ffa3e2c0c88ee8818f02bc4a5873f036a09c4ab0804f0e220f842389571018e05a42528ffb1e823e2484382b91f5a4154246994d22691296ab0804f0936198c7e98f4287c302ec03e894b072e12941f0930915310f86057871100fa02ec252894b30ca1cfc0da839704e2558454c83e10ac92a669408a98929709c405795610e96252c54d986516a52a6e070969f03ae05640e54a9995462a6c54c8d7d1539250e5a18b3b166e35f459e4833968e521a253c05d128509c605785bd017601f43a784a504e2129c45586750cd22d42253cb471b6e328c5b944a596da2dd45c58d7d16b509c6057874f0e7a1d0405d805d035a250c0d9986500fa09c42d790bf21b63f1c19a8b251662504c5914271815e1c4402e81ad128606dc1388add009e2b4c1748b532abe20cc25384a50ab52d4e6fd83d7078a13525a6c3a1165d27960c88f889297591c0af8f51039524be7c08ff503223b82481c3c51d75239e79e82b9209920ceb1196f712065cba2a1d0bd078a43620bac0692e3501f6057807d106605d42a183bd0e9e0e3c2b2c5af21ed150e057883330ca05d403e95610e9e16bc0a144178b5e105a0bac0af1066013cab0874f02ea1c442b283970e7e0ef40d581b5071e150c6d082251c3e0ae47034543871e6194027956115ba0f842a18b2907ae3c7c10643e195ba0f822a1d35328b222a445a91ad0eca45f42a1965117420b745544565815e20cc0ba874f00fa6194027956100ba1c44c4f874d2b0a191c32b86550ca208a41f8848b03963d0c1c7839506e2061c8888491a4e607ac31082a10aca1c0cd12965b03ad122eb4f80db03ae4ccc76087032b36100cb2d43f182b2569a1f0c4cd13c90f5e7ba8ed503223fa203ec175015e20cc3a7873d0e8206b402e89430e2261941388add00fa16bc86d90bf1f123fec1e29a231f5a5d24843407d815e20cc3a081b702ea1d3c39e81ad00ba250cc328271036616f404b894b00f909c67258e3d2ac20f1470f407d8e222b4c3888add30ca01744a1956100fa16148da93332abe27dc03485c727b22174594875d28b24d4a03ed56115ba619402e894300fa5cbc04384912b32156a03ec7030c2614b423d8271091601446e48f6716520f84069827926a618cc03e8989115602846e7877908860f5c1f8448babd6093c33e904e84e31c0c309846307c2239c292827087c301446e48f67165209e49a9898928b2373c45483e9251a155c28985a116f109c62318703268a4d6c7df989d07c22aac289855b0916420c49794590dc222bc45488b5251a1d942d08271214e48ac5f04ad395ba01744a184cd15a52b760af939895a76194ab089e580ba27948da955f28963ef24f2c6850e062794b118903a4e6099c481866293cb0abc15481e124e65aec2ab494b835a5c54b1a94f306fa17d48c092510c9e09bc1fc972f095a510c8ec4943871e0e54c3c99d50dae0c0491d4903a3ae124c248855a906702bc0ba89030e921d141de957d022261941c788332d32430c7c7834925e1240e0578175022261940ff81b91203558441985af202d20ce99e87010be2075a278cc9909e2333a0bac17506a704440574175812e0d4c4198175192234b46db8cc70cd61a3416d8ac482eb025c1a98833120616c428389011a4206b474c80af0e2205d41a490cb318a05949cc8c42920716c428389031b6e451a481cd2312033344672848718ed20ce04b945911661d8c1a988331b6e1722419c09728b222cc3b188a9251a1b841a985c9106613d427c8c6d174e146417686f326c920ce63a8f7932f232620bacbb517ca05d45e14353815e1d2c1de838f06a616c4ab090872fde0d24c3290be86a702bc3a583bd071e0e5c25a9459116a1d948be83cd07960d4c2d881ab036a06c47fd8f41317a3f1a2a1d0a732aa2e62138c27117a102be05788330a862e3c5c695b7116a1d94599880385b65fd22a1c833015e150c698894b1a5d150e05788030b621d4493a81b7037255847ad911d0576150a401c0af1066240ca2c88b50eca22a4946890112862794b43816b0ea2200c56949e5b0d645f45f34943815e0e54342890104d2025c419890328b222a48b0928d0e2627948f18add02d65a1c4a14add916a1d9445491610dc22b744a1851926ca0bac176838118060e5cc2a4943928635224f2c75128b222cc3b185c911524a342df9561216e2794cbc8ce70d56385a4f2ccd309ea3522481c0af1066240c3a890ff03725f0c87049039066) (ReplayFast.packedGroup 6 0x6e43a8808d2346459c24f868129d22402046d561011908561a48bc6811b02bc007806500fa16e40d681b7036606e43a8986507b21c0c04696b126d6066c413923d31e617e4ac1910f20063f347499117220e1c84079841c811b660c02782e933aa46ea032c00f015e02343a891670d061a04a7483e1015e003c046875122ce09c4341868129d201f4795884b2d62103456f804f042a0ba4c3281ab0352105c181958d11b6088c1d480648607003c057808d22ce1d440d4804f0d060ba432381ab00fa19243878107030e58d4af78b9684e31a0c34094e9034e06c48d1890083d700a49a59990831f16040249500811b619403e83d9015e1d44381872300ba0944007808d031e16042be86d503d609c41c58a9d017e135c133918884e315f436a86d90b0210b4027805d33064d3417484d731e63d6483682b9216107ae3a88723031e013c0d581a903d656341119561104d07ae0d481ab0b0210b43a8838705d263cc413418fad62013c02e8251027a04ec0d381af25b6075c01995f51fc2039c2bb963f06de0e1c181408db0ca01f41ec80af0ea21c0c39196b1009e0174128800f1e564dac48182710b0215f42ea842b15a6579cb2196d10db214a4046818f071607ac1e081cb2e12310c4738eba83d712ac9838b2d07ed063e027805d00fa660c9a682150cc607ac92894e9202902362be85290db20234c60818f2a020dcc10a81ea92075ac4027805d0276069c0d881d700665f1407389032fcd279677389e51ff50fde255925107ed0dbe1c58ebf06de4cd48c44ab9a12a3a247a548e7a95e0e7c4a5435b82760d6a390c449087a44da2a1c3351b1d12762a1849d2286111c89345438892150a2b2c22b0452007c03480c48667009c011843100de0482032c94b06662fe45db8b331b0e2ae2007c07d001e01942b285ad01c2075c09d998c8acb019400780af00fa16b4290875100ba1c94cc68ea1094e069c0d896cb07b617d448045438886112c895449d888a11348944271a66e685c1384065815e127403e800f0ea21c9403285432a5e3fbc04281ab2abe0f9c8c44543815e127403e800f0ea21c94390806500ba06ac0d385432b1a06a40279561319a15922a1c471030a061cb1a94bf0a861254739406580fa003c05787510e1e1c8403288e6962b16642cb807295a7160430187029557188c8d24065aabe0192473c0af001e01f43a887252bfa1274387872100ba5ac40d581a726d63b4c08385432d624dac769981f009e5584a4a88e68a87061cb1a934b24a2160c2a184ac91cf3b4c73f958d303e3c3410686a32f96102242fc03d00763c5a24ec00f015e01f4473885f0e1e1c9439095fd024e0f84251849d1fde4fdc02796b12abe6194019870302764ca4b2e862d0afa17dc36c98ed28f2135c54ec3c103952406c32890091cf02bc74188e695330e9437692e324d5250e3128d748e3f2fb45dd8bdd0d161c7a473c07d001e217cafe812711ce557c1f0490187822b4a473c85f2bfa1c84387807d001e239c032d6b1009e0174070803325a2019409d87030afa160499b99bd0a4e180cb7b95991e425cba473c07d024e0f8242fc0af0ea117ae224844321c5150e0c285ea892747fc896435182ee649c27a8ada83d30aec794414989ea2af2094cff91f0e0644772400fa55a06e400741238a2e14da007c07d015e1d4438785b9001e591cb2b81290a42048a007c0af0ea2003c48085ac801f02bc00787510e4a07a4251849d015e1d44c3281b703660384aaf956102920df45eb93fe8293420c0a48ff71f063f148698f3f20fa436485c803d088614c4068823d1e6507a605787510e4a2c8a0a4c3a9168a4e9c5c6400f815e1d443878943025206e40074129acf204a4a7a96733085003e00792ad0291050eb3d8142829302bc3a8872517ae0b841be826f30ca5cbc5a9400fa55a61944a185ad015e1d4439087250e1e2c8caaf870300fa5ac4027805d006659740a48493093a128caaf81b3036e61942dc855d2ac2217c36d857f162a48f454c972f001e07a47b48b2923da03b406b8aab0a86239c22483c506a2363c7e2485faac25ac4027805d00660524aaf81b3036e619424e84a300fa1574841885f099a4d2c1338c2d0556480c5558a9d11ce0f14592cf3f0572414a42fd72f003e088c1068aab16525f1c473885f078a5f32591d86515a755845a94a9d9eea3cbc83a8fb7213a00b408680d106a2363a54dc26726952a6630186a291cf239c83a494b993e3eaa0dec5950a4206f42f5c1870bd5250e03e80af0b2a1d44290870f0b722404b238123824615fa480c07d0a42165439295fd0b725b2cc32870320a220ce0d9857e82475ac456e85d70245129eb2396570af9049e094812729ea0192248c45525fd02be3a780ae89170b6cc2840af80fa16ec057971903626634245842d29461bd4b6d448b809e08a403e97190b5e5584b0a81b5071e66c220bc68115be5b0a1f3d6352b1902be3a780af036206d40d583bd00fa16eccc6969930ca55842d78f130b5e0e3c138858108561c0cb6899b086e36634b2380c7ad96481475040af80fa16ec3a686510cae5d44388874f15ba6194ab080c7015e0f6413881a707022a6c8fd92052d9616bc75d97c506a70f14bf342718b024cdc22a8702815f16ec3a6865706fa069c05740c780fa558438885bb0e9a))) (q (ReplayFast.packedGroup 6 0xa260078288992b003c8e74c77801e3a42270c00f09c131d600794fc98df003cce94c61801e661262dc00f24c13136007972a97c3003c9a84bd1801e50525ddc00f2ded131e00784c6976f003c9cc4107801e041a18ac00f06292e9e007955a973f003cb1f4b99801e59125cbc00f2c3d2e3e00795f89713003cad54b7b801e538a081c00f02052de60079598891b003c2464375801e0dd25bbc00f23fd2db6007916296cf003c8fc4663801e198a36dc00f0db52d163349942967b0ec44e04b3bb08e33e259bd76d2b6d17d617c85f483130be40c494f89627616c6194a6b8cd219d44f3465ba972196a532c6b93215278ea35820b0dee0cba252d63509490af60bb82bc929f1a84c4f9355038a13a2491d85b33c924460b78a6a91b749b44df48d1801e05849df86da9023003c389941527311ee6805979c8f3f5be450a4727a542343a36bd555179d1b5600797348d9f48fcc0c465bab6e279a32cd23324ca1bb44de46518d161a5c4fc415b801e056a0abc6991021051e1d08156828b051c0a24649814e236a01cc14d0071006634780188bb3165cbb045d7a46e313494c45d580763b0a2e9c43d0f3d10763859928854b19acc7e42258db229920f1d63511a102460a7938e80c710fc20e4039846644e200cc39b2421003e01c91b5007258a400c80390122003c32d86d70ba619242ec955f009e0abc107832700c5024696986fb0df2248c324800f0cb6174c2ec955f009e0abc10786d48073024401c8702812337f437b80190cb6192496892d301c20abc04885d51c3d00660f191b50031078e00c81e3054a1bfcaaf8ed31b0a4cccb14804f01b6089439342a583c6006437c85d72c52557c32841e3929e006600c80e91bde00640279474803300640f192d30e05078e00c96b11b71006601c87030dfa078c007801907d20a943678ecd0cb1078e39298c503c51c9e7198e13057236aa36ac01907d2174c6ff8a328cb35a7400c85d3141228cc1f789e68ca3196c32482ad00320fa42e98b448baf00641f486d50d9e174c126831f1f81175600c85d31b0637cc81b8e68886317041de85be812300641f486490bb20934b924063aa1200641f486590c9212b42e998831be6278c4cb81f512f9016e1d289b2801f003c8da805b001e1b5c2e985d900c61be4b148b23064e2444a5d8b3c80c7003cb14800f0ca217542ec85d71646018c37d963d12460744b58933303fe036c43c87b90862371a031c05b001e1b5c2e985d500c61bfa02dc0911222003cb1483d92666074402d80db236201f408e9349255a36b2048c00f07b22c4c393809126652c4e8da800e8e4f244400c83e90cb219242568d85001e1b5c2e985d503a201f458987270dfd2c4e328800f2c5207440ff83d90baa175c63085d90df658f44918dc710f12446aaf800e8a071da44068ea4812355ac8d84063864e093cd13400f801e05a4031800f00320fa432c86d50c9217542eb80910e064b4403580db288607447f0807d08620c842bd963b0176375c6db8e588123018c00c83e90cb21b3c3249a530e02074403e8911095a140c76680908a0716c436b85d30bb22c4a048cb3b1d51018e00785030e06074403e81b300c604740488169166d024636a97f680c7196c0e881b7035a19644888091001e057c03181d6966f140c380870303a206dc2ea85d72e7e636400c83e91222196432484ad037206b432d86d7070201f459d8e99166e39da59dc6d70ba617642da8b13acf61c945894911ad4e003a281c00f00320fa432c864925a2016c06d80e128864ab40e8934900fa0c8408e98cb0b6a3982007c6d71676003c28181d100fa06a419589111b59140e0078b3b23ae00641f486590daa19242ea85d725a201ac06d80e928863f84218857b03a2372c05d8dd70b5a36dc74c400f801e475c00c83e90cb21b5c3248b670e06074403e96ab28ea12b42d6850296cf2cec00791d700320fa432c864925a2510c2d6901496774ab400786d50dae1b3c0e881b31675003e36b85d30bb26314380870303a2003cb55832b06520a841074b4d863e0ab2281cde71b1a06446e140138a0a140c009408d811a3f0a5a3c18b2a5a47f25a2cdff1b22262259ec04f041d2cee0e8805d036e4d3a0f1c01907d2196432481e2966f0e6ca574b33a6b6377c1114b2d8f3639b2244ceff0912404a594c3a114b5128636c84a10aad2c9e07491d8964701f40e84ad580fa062a569c2491fa52a76267936a925f000c00d490381ce4202480d273094d236e34285052ffe1544c52407db0ca01f2391c58100925d8474e45f5a69a0e02252c5f5030e00a2046c08d0949150e1ec85952fe506f6d0c9204830b06140de96ca84e30e845e7407d8a86003c138807c8e430dcc3954575925e0f147bd4271a6721c041ec97f2831f09c40d581872c6a063a138c581009209c22a1c00f00fa0dcc03e800f267216bc87d44d788d638ba253c4030aad12467608120882f05342a143f79e92417415c9092844f089c84d904b05823cea1b9c3d90e010dbe2ba849084a30944253430383ca6202138c57d0db251e2093d647331a049a128c521024d07a68f283c0815f14842bf408d856e07a2032c293054e198a007c0af001e0194046875122ce1c3c3248adc811b01940af812101f601f4b4c8521001e09442ca8ad480cb003c0578065035a) (q (ReplayFast.packedGroup 6 0x21ac31f8d050e9e30444ee8cbb0d1e1f1c67f833b2d890ed61da8b61109a341431fcd0313ba668c67f41e997920bcc68183b516c22a7c67f81e915d221346828bab15f907a654f8cff076a2d840f482fb1792340c9829221116a2bf4682874f2dae602c31f4a9f9792340c1da8b6128d62ba43b3930503da488491788b52b6e34120f4cbc905e60ed45b081e919121bf43a78d0517564c8467f946b153d32263098bc91a065d6cc4899f7111107a63888d03003624bc64a85691af632240f486f527e107a63098d030d1e006c6798c950ad22f24386975b1a0207a423586f5244a32ea644cbc9076a2d84c4a8d011d0e08748388d030c2a31b64ee8cfe96af15a400d4145828a3f221dac30516ae341c501807d07692d5e68182ef16ae34145d5955298d70d2498c9624975722a48d68e8a96af2eac53c839d05de2d5c65d932b19d637dc6794b5796ae29e25d5c30516952d5e5ab87f524b633cc0bc965296af50c45014acfaeb61c7254fcae904ba5d6ccf197648d6309843d186bb0d7e4b5c35849dd9792517431f48e59856145c62044af8b722eac2578a9f06bf0d7c66c88e514590d7e1cf971718d628a4b8b839f18d6669445d918324a62b3c1af86bd0d7e27742d0435f8cce172cb8b8b5713e60e7ccd288bf0e1a11ac43e839f334a22ec9298a030a2e169c626835e96af1c3c33385cb073e669445d9183117e2e5c17589dd32692b3e1cf99a511761d745ab990b159e336a5abc6bd0d7e1b74c9f943695fb1b74c854a9f975634dc1cf99a5117e16e42578d330b96332c33384b8895f2a7c69b839f334a22fc4618765095e01f450e44af90ee34dc1cf980315fa14aca358613095d2a7eb8b8a9f073e2d5c635d28b1176494c8c182bc96af2d5c516971713e611ac1cf99a5117e22ec9298c6b263a280a635c70f0a4216545cb8c6d0aaa0c6c4254b57ae2e28b451789f31ede175c3349493130e27848c88a02953f01f45168a9f0a5f26845ab97170a5e669445f88bb23062bac3218c8918d6280a644c70f0b2a31b424f8f2b279214045bb939d080641443814c6d8b522784bdf991898d7145c7858c4d8dda26e25abc39f334a22ec82f8a2e953f5c5c6268b57153e11ac1cf825d0cda547a626c39f334a22ec8c199ef130d302e33682dd0f9621ac6dc4bab8b7616e45f88cdd1a7611ac69d835d14623b3c78d46458e1a19125a5c07d14052b3e4728a2e93bb190c1b048298b8a218442e886b24a620a4c44485fa3d637023b6c16b11a90ee6370871b077222d43b2917c8d8b1b1442f8c928d8b27740e8807d16962b3c3b686c518161c4c17c97eb02d632249ef8b538a261b6a3b6c397073e1db25a5cb4b2932230c3b28b4b3006323a5a5c3a517552ace1d59165293529be1d599a51176460cc6a485f9916323c0888c9110be2d4c5a58bd10a262acc1d38a6f2c2a32246bb8c6a96a7323c34782db0dc2554c42a88b51b6e1d94b0a97f914dd2ace64881d1077a50149408ace90bf302c1308bab256646b43fd8803191d1fbe3a794bc8edb501460546c597561bb44ee8c8902ee1fbc8e945eb84023642280c5210b2a3cac36d857f0636591a278c6692c3904e627884f909ea31b2043c3cd0ffa1fec8c191610d89005600a808700fa06e40d681b72ac2017402796b128c204e40b2803305520c8c6e341399b8602ae17d8da8802b01f40dc81ad28c2021cac18139015606e40d6804f05d253a456f96b1036606dc0cd852d10be3b8c7e28ff71e7e135483e90d721b642e40158ab301e605342a68551047a43642f5918721a65ccc3b692131ed61e5428090d507a600547364139837204e42d690da827301f40dc81ad28c2021cac140ab80fa06e40d6946129d2021c055958309aa0c5c7268139172e16fa09cce4d0da902ae0dc807d035a518402782e929d2021c56f81b7033612d405587510e1e560c26a8139062e313436a4351862e151c36d4139a30e3b8c7fb8f3f20fa0b4409c40ab80fa5184ac190e0810f01f40dc81ad036e16ec2de80bb010e3b6c05542798db2151c19440ab809e0ba4a7480ab04f20c8c4f24279809e0ba4a748adf28c243ac7fd90871dce40aca57827906a102ae6e099b0810f1c4402e804f2d6255845a980e12abe02ac01992d100420224043815f2b8a0ca470a84070db21cf42ab85ad21f52d4eab0871100ba512c1548467040237249398dcb204e2d4a6e5c7110629372638885ad171227926e3d58309a9370e111808c9b834d6cb42487f8d1a21fa6dcd2cb03da50f2543c26b1e41002606884bb0011244654389d7122231226d6c6df0dba34226d5c39f1d9536a610083269b431bdcc68467f8c4619fc9ee4d91a6962f426c7c2db309d2f4e335867913192a9e16d8bd283a705bcbf288570f62074c5534d8d82d653e2553c2cb154d361e0b798c29b0b0b6c6a34d8385b633926bfc6ef1d3d07a62e6826132f9003e00781e89af7003c9864493801e124a032c00f00c92b760078adc87e3003c1f84d75801e56a26b6c00f1d7135760078f1c853f003c14f4d23801e44d2690c00f1e192ec60078bb09a1f003c8884ce9801e5f7a66bc00f20790a3e007828e99ab003cad34cc9801e50b2663c00f303d32de00794ac9957003c86f4ca7801e633a302c00f0c09328e007971e918b003c4624c9f801e3a8a26cc00f09b1) (ReplayFast.packedGroup 6 0xb6c04b88e3269a26e429b89f323c611c45158663043a1d7a1afca1d012e28c417586d906be14bc52d8a708a5f1b641758097146229c44e786d9143a28b404b8a310c46212c533946b0a5d0d7e36c8a1d145a025c5188a291ba628ac52d89cf14ce0d7a52dc09705fe26e4c66853713e5212e51682db05c2422226fca4d145a1eec04b82db03d20c3423d85ad1096127c51484df05c260d2526ca4d0e1e1eec04b874f1462296c5cb82eb0a4216e45338a71945660444dc4a679f96498ca5182fb2789296e3dd80970a421d3c51889b90dda0edc93688bd0fca29342dc998d17a204aca5a89a0949b27cc516874f146226e493688bf10d60c34afe8c5f13c125ae42988bf233d0c36186874f14610c361868385134226e41c389872f2e28b2186c9cf12d6261c12e87bb033628b41868a310d1648744dc496b939e1eec39296dd0e9e025c25789a105de2874518839f024e3cac0f485170dce3134366487187862f5a3ddd4a505a50dd61c2979b0d065014bf5932506e90b4e5418a5b12d629c41698a6705e60e643dd9447151d0b4e538887114b60b4c546868f05b62eac17094bd151e044c1488a4d0c262f445ab86fc94e321c45418a5b05a62a344b5874f0e822a3cadb88a9235a474c5338a71149a501496e8b2924fd29c652d8a8d10e21d3c0898a8e948f165400d487194b62a34548868b24d60e9445d918310e2299c0b6944890e32a34548868b14b60b6c43883c32dbe322a501d2b50e311eee1ae896b150605b48e987f524b64a8c5389375291a07a2169c2d3148e1eec50183871506296c546896b0fde2a4434583a50dda49ec45e87d90fca619c52694dd296a07a409595fd331a29c46c98a7e9407296c3dd871305a6291c5468a8f0cd21c7445888b510d61d9459482db2e0a044c1e48613149a0d1c17c8383064e50bc65b87028f772a345338a03152239c40b687bb14b5280e5338a5b12d6659c3a78a03115246b48e98a8294072a3cadb8a8c85a72a341698a6704ba296c9599221116a230c93d8a9132ce1d3cadb8a8e90e32a3416e827305c22eac3a88a9107525e5c1e18a4d070a41f2169ca8d05a62a4433682dd14b61bb46d19797074a21c41a38a4d1f4e0e145e88613285e31dc3814871951e2a3425bcdb524f50b4e546827305c20b4c54782dd0e9e2eaa169c96b151a19b416e82730e0e0b8412d868f17560b4c0f486df29aa2154c0e8a032a2a22c42778093013607b4309920b14e221c4b7395850e9a29d454586472b3660cc25b85f32c86428a438ca8d0d1e0e5c39f887125f2641452d42d3951a25ac33695b711621f2c4358e852e0a646c0f68a7100a22a2430a8a8b0d3a56141cb82d288b7509ca35845b0dea4fca648c39f3005323e1688a029917291ca028a4c899f025c4b544c588be019c2628ec11c56133c3314c89a6a62eaa636c44902aa1daa26dc4db27a130ae1918242979300fc9cf4bab858207425b0d5a52a0d2d2e24a85ac966f0c6c36d42c1a16e06dc0dc8f3b21362cdc160904a966f013c11190b7035a06e4cea90b70372426c02782292586560a57ec07d14812ba626880de818305640604acf88be618207fc0ff034e50aa54fc1073049207626493d08fef03bcaa6830732fd1db611994c085a7096c16983e48c9b05dcba091a10d861b2c92d97690c8618e43fb456babae51e42b4c3970ed914e6376947c895319dca4943b994ee2d7c1dc8bc6824b0f6438140dd8ada15ac29385290ad21b442cb859901ba0f642ca855d096a138c326866108e21cac8f085ab229242cc89e91311fae12a429c80d7008a00c440e8a9f045a01640a5814d1f52433c1ab8124953f010c06d8b148bff1a5410e85fe86c70bcc130916d0d7a05e4c2d836311521fd438c925b0c664aba53cc10325c91146ac0845f08a2625248ac7071229280e33b93952f0609fa493c52119290c363a7892712d6273c4ee93f1145a0c344dc49278e9e25ac465809683d3249c0f48c2b076a341c1dd94a514f2280c3edc3bd00fa575c05d46c1af2a1f6c6f443bb83d230ac68286c115d20eeca028b611a062a7c53c976d2aa52a7e3608ae903d230ac1dd940516951b061da8d070d8207444eec5bb012d1b061da8d071a0a096cbad83bb2dce561465d8d0119e665dc38e43bb9a0634141da8d0703d230ac1de8b3714f10ed61da8a7907762d2a31fc2d10d8260ea1ddc1e918560be41da8a790d32249c04b83bb1a0a2f241c286ed076e48cc67988bb24a618fca3c816b320e2f449ad851324c6169c2358cba8c7f0ed453c8097077634140f48c2b17920edc34c86ed246622fc9058385124e3404743814715d25facbce81871b210eee1da8a7903d230ac5e486ed140601f41dd8ae925de33fc36e94ec87772f2437699fe876b280c679816f07765fb43fd98471a050ebe2898bd0867712fc41899aa83d307a46838bc91a0649ec45d91831406474c67941e9979207a453c83af05e6340c19d8ceb00361bcc09883b50e020d1c1a187e3230661d450143b583d229e4ce8874f1a0a07a453c8bc91a060ebc179975b279e1b74636433b979207a453c83af05e60ed41b19221116a0cec3a78acf1a090ed60f499d114f10cee5e481e914f20ebc17996e1197633cc0bc83630fea496cb2941e99792340c386975b03d2184c1da8ae904ba4c1416e87f32416)))) (q (q (ReplayFast.packedGroup 6 0x11c412b81611b0a09acb4492731a5a4f8c1104193809228fcb0a8c6308f636142d8968902ee34b40c9810b1e55099eb0a804904ce311414496150092311460985bd28121d2c61d81b133190a26b0a804904ce2e841d0828913a601f48c89281158d0a26b0a804904ce2e841d086a10e22315c99088b50eca0a240b0915f158d0a26b0a804904ce2e8462b9321116a1d9436e84710742247c350871113a601f48af8ac704ae09ac93982210db64f8cccf82eb187634a468e426780920e6c1339791262e1fcc9108877116a0a24970828f037628cc9c093f50c26483451c428f9a7a23fc8c88b7285134c5c91088b5297232640dd865a84cf01245f18049128a05dc4df41bb87320bcc8e9817710950586238881a80930b6c02440b795d64acc1aa4049809216f4350874d072e234a024c0b70d42012400d81610e960e5c347826105b606ec13382f3051228ec50c97cf2bce1bcc10b83470fcd0a2616d83fd2fb25eaa133c0b70e9606ec4e041c5a62e4bec40141618b7a1a843a68397016e05840ddc39705b60f343fe9183262e60fc5f24161938228d413082db0cce48e451d83e50fe64c5a024c0490b7a1a843888043037611c40e2842702c2099c342866304d62a1c8c4892f0b2a5f4c16d800105120a7c2d7980684cf16f4b0a82e126a60e448444161ae3206c40b04221a84a1b6a0b0c7110d4206ec238825726a608840e284210b7a50e4023804300921574b0a819b331a590c027862d162a01cc381835902c201f41c68f7520fe3edc84285311ee1095e34282670cc508861708289051e0a7cb1841c58b7a1a843a281bb287211c402197190e22679c8ab9a11038a16042c1892f0dea1be458a934b0ee20b849a982570cc6126c8434047b19a498c21684230442011c09d9328837716f402186a10e8a0124b8c83970aba02dc25a819b05ce1dfc2d58821064e633493194a30dea16040e281bb02765c4c88f894308a2562c065830326a63fb484f90a11e6e10ec1ea8b60864f60046b0855305b6118c27c83271935118e130868f0f4a1acc231888709da1f3c5b4482180925c641cb80b7085a0b6c2a9832704c235145f293231a7d154e5f78d5507be353a193cd61300209844108bb519524c8c65742e78b7a012452385211d421e342d8855280935c641cb85bd0d4202dc3888a5b121a0bcc48c8043129e0b9c5cb8ea1331a103c213812b02062a1cc899355149a1a241934043808601247f79a11341d0b9e38886a10b7a1d1452d8919041208a448680b7129e16ac22d82e7149b35545268b8685cf0b6c10e904701ce0b9a486ca5b0d4224349e98bfc921b02dc2de86a117ca296c38885cd121a2fbc4a78bb50cd620824a7c4712872253cc894a5b94b602da410c4f91041296e9a99719072e246452d8bfd2c9a2c6252dcded156e2f944e0915f25f645fa4a7c20904d6099c58a9188923310b49f0481b8d0a198a3b8c6850cc609ac54d43e39b42528a05bc7710e960e5cb0a86a10e2202dc35a82db11a62e8c1f18801100509d61358275150d0f8e16d868f10d6604cca28ac9182a4f4c238868518b2198c33383e2816f02dc03e874b072e585416d881b11a749fcadb481b85b617e45d1821d07be31641fe86130fd351ac1c882e11d0e41021fec6f105b648342ff92290c6a0ff205bd615016e27521efd78110364a82161d4a300361c0a05bd615016e0b0a193c6f1043a1fa2161c995022626b205bc71111a602dc0f5c63d172d02de46986690e960e5cb0a891905b616f4912871107b21bd437c9a1329461ad474380b703d6009400e827596ee3c6205bc6df016e2e54a35821d05c241020f5c5bd244a1bd4a5186b534261be41ec82db0d1e19a41cb86a10e22642ca8a88b10c2a482c435988909de09d41ef80b3038a02fc16181eb284a585c102832691a719a42de874b072e5854350801b11a624664e4964b2b610f3e3818347079d234e34782db123216c4a1c88d30c260a42469c8d320d21c0c9c082e71642274485a842334112466ab090b08ee3585452d8a630ee207a42de82db0d1e1a843a683971736025ca4b88b5052216bc3b286130792528c1a386b5024a087474390548ee316f416d868f12321c4404b998d172e1dc44a74a63ac2a314252dd61500fa2754b0a8b9b02262cfa526c2db106a038c5da48358cd613e441a96e486771a5c05c833a945713d43468b70929319ac34782db1291278634484f5305e49ba471c853117e362c2d048b982f246f48b8925b116622e2425d3cd0d7a391a41cc68b0cda0b7412e96e31f0a221c41c47e38a4215f202fc5510946017a3ddc34914c51d7e11e82410d5d1ca645f886b3111158e4af977912b5137e1688baa868750ec394430d8e1e2e5a0a2c4df099e284404b875f139e0e740a289a11372530c3f1918302da53420a2c75f061a5d9c4c384df099e273c1ce8097142226e409882f30de64c143f892210fca21044618343068e05142b18a3124f628b22b1c70f0e021614497856302f62d4a3afc30d297a261c168852f85c22eaa26fc7bb145a0c3416d82c105c21a0ca5e97670e42273c4d0835f868e5de2186c74f14621eec04b8a4d03d228b41d4830d0b7266944f993b714390c365268a2d0f7607a43a78a310d320c343878a1d0a2e137c4f0868106be14bc4e78261137248744e7452f8752) (q (ReplayFast.packedGroup 6 0x442c982f117a2256a07ec96305a60b0c4ac822112e625c416e868d09ea03f2161c2d3044225cc47b890125de25b499088b50eca22c4435866f280a0e5c4ae897107be0b6cb82896f07920c0c30983470586258a480c22112e6256c4b8811312b923fe23d84f9090616c462e48f792be08844b9894712e1158e16d8baa844325c43a7957d04422d5c380834705b62eac17087ef109a158a110c74f0e221b6c17582210c8e1cac49782db059a2eac1a382e10f521fbc4af42218e9e1d1c1df82db297a14ba02ec05d04411dc602e877084eb017413a456b80ba15aa3edc05d0fb523d602e8a86918b01746c845eb80ba17aa252c05d094917d602e85f48ee701743b941f180ba07c244fc05d1201226602e8b1486ef01741bb489580ba3df22c9c05d0b25212e02e8ed0906f0174590482180ba3c6240dc05d27711fc602e8c70844b017411247ed80ba3dca3f3c05d11891f4e02e88368eff0174ba5474b80ba4412041c05d01051d1602e95d68d6701748c9469580ba4d5232ec05d284900ce02e80328cb70174aa1408f80ba023a01ac05d006918c602e94028c370174a00461980ba544a300c05d231117fe02e94788b7b0174a5f45ab80ba4d2a2c0c05d25d915be02e92de8adb017444a456580ba49422a9c05d24e513ce02e91f680530174014407380ba01ca271c711172e16ba24dd6870b4a11a436242c784560444530422b85b61a3c16988f511ee1a8425a894714a2138c529822b0936316c2db82e1148a295c52c825b110a146414880fd116222a445988b50c2613f43e5920b251a1d8c3b2980b2ae6168c10b809302d60b1c76387830b8e5a441e844e385b61a3c27c80fc8937297c34482db128e294462d8a45110a0a4445886132ade1f2ca3b938108023a141fd81ed2a7108ae350874d072e0efc62d9281148900ee271874f00fa13cc1de940505c201f41de940500861a3c18282db0076010c1d0849b17862ab4334871d04b60a4445886130c2a1f2c3a68bbd28de191c6e8403b85b624a45e18ce307be08741fe90430c3618642b2935b045651041148f312046007c0ec907700d200ec01781fb069e470c3db8ed7019a1da2279c74f008613cc6128b9305b60e8446944f38e9e010c27189471b0615bc5e144e3ab0a0ef41cb869d0e9e010c27181c509e62f0a271c9291849126e0c98bbe88ff02ec1694463870e0dfa22dc68b113d11467da90650abe41aa211d1511fb244fa209d1ab0e650f564439944871b5b8c4438d98864f19dc3f643038d1a651a173c46b0d7e1b2c9bf42cd8e9e1c020aec74f0df9037634f985929461184931824901ba648c0ae80730dea24642ca82cd0a0a4b348cd95ad08fe3f5423c810314f21b6c110802905fe3f2a166c4e32c0a197463040dda946118493182490d3e616416680730dea03742829546859b15b499440dd81ba1392147c2e12f8e2eaa144c2d11319099e51c898d17a622020c9ce9b0085012638a8043ac2a16f435087110092064c12b9719072e0a240218ba117962f8c13086df1872525c45888a9241646b41b082eb192a508c48584b503362ecc23894390ee2011c55a8bfb05a2607434a990080870a240c980492c2a099c02185db051e3ec4618428fac2a01240c982570b7a1a84144826700864c84458920b115e145c36e93452e320e5c3889791123e508c60984712872011c35a86f128c6245c17382eb0ee21b6a133cc45053e33e2021c2892c2a16f412b93450326012402186a10e8a099c6188c5718261b7c28b945d0cea4eec23486b5115e2204a6c8ac708b62d0a133c29f051e246468440438d4216f4a1c84710512585412b93452e320e5c0c980490e22011c02182cd1b5a315c6848d5f05e6098428b8266859b50e40238471129e19f420082e10cc60964cb282cd0d6a3434c7a8b16859b1bc417382d1059a37b4590829b16850b9e5638aef05e61b7c28b8630859b087437882d10bfe41043098124851358542de86a104ae1d149a29719072e064c024871118c6255c6008d111a8e0984179851705123594a2e8d690b9a1bc410e937917160b344a793531bd90b36659845b08d23c5458e42899a22351c28b83970bb61b8c14484712faa16ac65983ef225d0a261338d69008e10b405e84ec84cf1a54378821d2dfe518c20787d30599095e0c980492c2a095ca2e826718c630046968d111aca1c3417986f30a2a172c37188990fe24c5a133c19304ae16f4a2e80492c2a099c5d08c3b1862313c62b86f30b0e66cca0d88af1166304c420876308e2485c8d3840f09de4a52133c19304ae51740248fb104ce2f64bc88d2484cf064c3a582570b7a51740248dad08460e5c02186a10e2214541448bed17ea161c130866f28364b84501893b17662cbc175810b08e250e45908266851314546d6931a84af064c024961504ae318c4aa8953180234b46b48d111a52145410e86950b9a0bcc38693171c0637b43f987f1069a0d3c16c88771132483430086e30826541212bc1930092585412b828f05122f6414fd95d292d0a3e5e58d0d2f224c5c7018ded1a121fcc1a482d110ee2d8cc068aee85131b7c28a931b28262fb2133c329065607b46648c8f1569095e61d8c312826313a0c9c04904ce3004b0a8c63147e4c5c8d687fb0fea1ebc92d807d12ae5d3c350871122be0f3458e81931966) (ReplayFast.packedGroup 6 0xe140c48271000241f4ae4804f0356565c10743cf95e2096c34782dd0bb61c2c3879a1b16ca5e5448787c90f9a11ac40a8893197e45e49558f8d07d213bc55093070e4a0ce21dac6670b961c2c23497af32890e361da85db071a222c461876511821d8c30985c70b92161435583a9079d222e345870f334a49ecbd8839714aa016c03e838505f2328c5618c6e871b1a2c33388e91116221c40a91612532669493d86b90bca07b4bd8838d0e1e0e1417c8c6e91d31a2c8cc48d380fa288a464c47123d2198a463c995139607ac4e448398b924e0c42e47c585ba14ba2ecc5d9266d1c56149958e8ddf13d44e346e3939a271c98e89c88d87056401946198d8623d430c46c38d3e667a23cc26b08f2198a348c6c30b4119fe27c85c9231651fa25cd31d096f5ae4181447d8d1613e4a7d40a98152168212fc08104c2097c00843b98e9e52aa1c6ca5500fa016a12bcc8305b6095c6438361159a19b41d4868b03d211f445f920b10d64be46cc8303042e184c63496f9097232021b0c3610cfe30221b0c257190e320c25b8c8506c20e341dc8acc8cff12dc64283870d06632a23ecc8304ae11f464344b79752320c12b84b7190d095e641867f0036095c64282cd068e1d3c3488c0919060b6cbbc8bab11d22d22348c74f0fde126e16d852e84af095c536867f190619a410a871d11524a34ce3849a84af320c38a867f18f6095c6348d79042919fe0f48c830cfe29b416d868f0d223214021866918d213d45624691990619fc53685bb331d19fe33f83a719060b6c3a788d3190919fe64182db03365f8c5d544b9828e2ea223ed27b17510e36345838c8773320c4ed8a6f14da12e403e4361873e184c1dc8c810dd21a446418615246a31fc461876530062b34a35836113b50ee664183b918fe199c2e5847c897316b4b6e447d873e098416d8ba92c4a22fc1f284b90d3e31a21dcc6130772321433d93dc8773320c7f1867f15990d865a482ef00fa63a453642f188d213e4c8c421586c233f467c82db042a30a41cf83cd05e21fea1b0c11119f60854614894719f10b0e1ce9802842b0d8410a9983058616b210ac3b906c233e416d821515ce0b8412d866d000257240f6827f0f9620045d5874f121233f21b0c36115ce0b4467d8ae70cee096c10a82f907721c4c63781ed2caa51ba1b0c21525de33d4a028cfb264222d43b2836119fa0ef459d8a7686c308549778cf519f64c84454916106c1085610a847d19f6044467e447d88fa2f1a10ac6ef16be085475543b994020ee43718cfd070a0e0c67d8ae733fe1bbe3768bc687731b8c67e807d14ee0ee467d838715662b9a371cbc7074233e416d86e30e9e234c67d46e383d233e416d8bab05c25bd43f782c32b0216bc6d88c7c8c6f363c29742c3978e0b0c31b87ef19f50dd6a029767077a0dd231bc47d280a0e5c4948cf888fb2d7c23e8f7f0ff911f623e8a00858733e467e8bc724f6230c3b28a01058611f65af807d0692621453b42c399fa4bbc67a82690e261bb40f482c322e622fc4358cf90cce374c16d8cf706063e3465c4361a4da2f1a161c2c3115245841b0847d18521876bf581ab280911f616182f111510d867b08a7685e348b45e342c399f656dc67c40dd885a0372141c449089a44ca110c1ed259503d6141897301ea25d411088a922c249b44ae42838506256c07a89750586257c0abc2ef02ad0b0e07a89750d320a0c4ad82c302d621c417842c381ea25d4cdd82c312ca23544b442c381ea25d434c99bb251622fc435828312b60b0c178c95905a25b7c4ae42c385a603d44ba8699070e57f44b8896105b66512141c2d3050625641c480f512ea1c244b8868b0586257cb60826105b62574376927b05e622fc905886b058a651410e896112de57f4295896512d225b43718636858703d4141986712b10afea9498e085070b4c13980f512ea0a0c4b089710d160b74ca2888722c249ec4ae428392b20a0c07a897502f618f434598ff12b90a0e4ac8681057e16a41418970857f256415f82c312ca257c07a897512d263dc4ae42c381ea25d41c295fd12ca25a4cdd80f512ea363446a42bf857e19b44b842bf92e21ae435e80f512ea1a2c16e82c305060afc2d4896512d21b8c9f5929912da1f1444388bb2be6494c30985a10be6190caea42bf85ba1ae407a8975057e116a161c2dd01ea25d434586b90c9e1a044b0847d12be0e148fe83972b950a0e07a89752842257c41c847d12c1088611094b912c10886442932112b225b41109191292e2592110d45912b503f6179836081eb03d41cb82c312b20884940897281eb0b4c11089730586256433b80fd2dce16dc4b4896728121c744b088b1115e22a445987cb107a4a343b1888d0c8603d44b285af0dbe66a48d383e909de12ac4b8809305ba0a0a07ac22112e60b0c4ac867705a603f44b4871d11621f2cb7388b30ec616dc4b388a9251a2234321978908de18e4a048961118e232407a896f05e24fd44b6897105ba2c3495c96132f7213ec30e952485e31b749fa896c81eb03f4b7385b712ce25a411089730586256433b871d11524a344468639116221aca0489610a321bbc07a937d12da4e0430995f312e103d607e96e70b6e259c11089730586256433b89690e3a22a4946888d08de11b428c85a301ea0bcc4ae40f581ea05ac46388c912be))) (q (ReplayFast.packedGroup 6 0x27403e8177149e0bbc04a87d70f764bd204ec9ab1482026617789c306921ea204ad28d235a609c0e9407b8132095c03d8c33012a0c045e782ed0436345433884690692502c45888af116a20943ec87652cd6120c68986ab07a1026608783ef0a2e01ec180809913ae01f4a658911305a20ea04cc10f07de11a404c830104d205bc429885124b620f4459809d281604bc521416fa40e043a097c3870d064d7a087c0950c260c044f5807d14e605bc097931d2d0e31e464994a3021d04be42b87b10595043e658861519690436236846f0ea501ee04a8301021a1784087883b00f6321c4f5809d8a2e532a03dc10f1076207c04a810d0bc20c040f985dd005e0bbc04c82730dca11a40978517299a532c1b585350906035422688f10ed21ddcb59809d00f6605a097ca0d00fa29f4a1887f524b651fa087c10f060204bc9469206825f46b49468c8713d6507c32181d2821b04bc321810d251a065464389eb03a7145cc3b4195821a4db4087d1ad251a283403e97a905790436097826304ca18d418082ef012a1b9443387a70fae06542f4828129160fb41f58a0d125a05dc188830b021e04341208753338a1d62097c301025e145c12b8a0d02ee507c3fa925b254504be097830110ce0654a458a0d324a4b14a0f41958fae0bbc643977713d504be18091ad283e27ac18091ad283e4db45064099860202640978ad93256305a097c5db01323a0404a830101362c3c6f28ae5025e400457d412f8c26528c58d8615163d026e0fa936c81330c043728099141a27ac4c881f511c221bc3ef97dc813301f41808099032a2bc40978a7d013634540b793f8832b01f48d981d31495025604a8195060107be3d782ca832b27ac03e809994e63b146434095912202641808a0d00fa29f436b8d150002025204cc3010dca0dd412b86710132345438c88a9251a283403e92b114f902661ba825706020004506807d14fa0256619817705de19c4495892d0dca2c4c1ce88670f4e5a5c2f185e5032a043c08683ed07d607bc0f9809501310dd64488cb486d7145c1f7853b02a614d2180cb7f16ca2d5497b8b8c818b072c06d80c484cf149418086da84bf000402d825f0c36099c187cbd100f9099e12f95fd04ce0ef452089eb058325240a2426784be57f45eb837d04b2193c39581450e9e5f1c5208a2713d61a3c152425f870e0e1403e825f1446290438583bd032627e423589bf0e9e4dd4961826713cd097e1c2807d070e097c1de836b2f8e26ac4c889c305da0d24360825b146e0a6c51e867b0e1e2e5c9d9425f84be0e1403e838705b60b84cea830f05820dd4b8e8379948e0b321bac25b1356270c176834907420a6c3609077147a28dc3159214861f096c03e81931356270c176834905361b0451e8a370c465be433d925c8583164c1c2807d0e1e0b043928145061e24bc56e8554861f270c70d89fc84bf0e1403e83870222264202dc00100b6097a138c3a5233a49ea02dc271070e016c03e819b05b60c3c336868b07521f141ba88cd13261bb493d8da31f4e22fc1a6834f0f96482c4359573257662240a28077089617521bac25b0d165e5ccdb88bf0f96302c70789ba861f1a2c4bb96df12f109c602d838700fa26344d38375137d097e000805b00fa066c13883a900021a64afe873104be269c51189e7137e0d241ba846924da0bb454c898d277a22f445d8f710fb21f9492993671b5e1af443c830f03da686212fc6992bfa1c244d388eb1446279c47689bf14665264a88841d08d2172c33888bf0a3a147c12f887c86eb1bb445642718752000402d807d000257f40a282712932230c3b288bf10d65f244cb8349149109c64a489ae80b70e1430d8bd08003000402d821b075209c4bf58aef22ca5262138c0010436016c09783a9042a05ac13894eb19dd09c61c29907030e0ea49ad85eb05c22bbc168907d038606fc7a1421b80b60e140008d1326ee5f5a097c001294a29ea02dc00103a201f4504400180021fbc138800104d21a0c1c3821506ba07a439785ad06ea2c8c506899b140a237c46e89b30d16016ca3d926b06920bb40f688bd15321f94d00837913fe53aca6193bd025e11b4237821b00210de62ae868b136649ac4618765117a1f943ec82ed06922a6416d8daf310e281c7b88919329e0c3a1bac70f164628344cd89b30d16107493585130a3222f44ff87e50fba1b6c4f682ff319a36bc5034271800209a41c3821506ea5014bf596dd25de07a41cb816b320e16b41388379075e33c4b3e85ea875f1c3c6be9687197e214c7c6886b0e4d0de61d793de84e30ed4685400184e20002178c725175500065a08000858b1a2c23482f111c50006000818996462832000c215070a0be40c482c515e20b74000837b05c251b48444001858a2bc41c2816b00020e5cc83980303da20043e58e8480030b14578866d05ba0e140f482f92c6a0de4170825904de1a3c4628cf12d0e0a944298c8710d61abc30980010d650b1617c82c502d60ea438793df0a26599a162c38505f20dec1bf82590cae0b6c1cb99a5117e482c3458af5058a085c55797cf043a2bb20c4c21503120be41c289891a160ed40b58b4f06f50ed617c83851fe633b45e885bd0a260e5c9ef438d89f2116a0c4c1e9031209c63a7849a831308541c685db15e20b7417087c50d1e096c1da8c87079e) (q (ReplayFast.packedGroup 6 0x27cc3588a1c82db03d40b68195139e678491088b5061656dc516416d82da06564dc82cf099e06544c3830b145a19a41b58a310036221416e83a3116222d4435876507920d1c381861331210b3e0ca8987145a0dd41d7830b028a0b3c1dd86df032a261cb8c839724f90ebe50e8145059e0eec0ca8987061612a44f942cf832a261c0a2830b0a422f444d083af059e5b2c1f48d971452100c2d842cf861614845e889a10e262e5c17589b9145a19a416743af861614845e889a10e262e5c17589b9145a19a479582cf82160b3a1c6c5211e562f44b23437583a628c2036c7130a42165479593c904ce2f444089647273a100c1ff806d281a18b4381436b832a261c0e98a2c832b28b4185836b14620dd4a02819486eb0dac5188a2d061606541b58a31145a1a2c4dc86ed072e48cc45d875d06164bbc7b6436bac160c2ca0289a11372044c516433bac064e52180c1272fa10b06afe85a9125e573a15fc25f10e10af62d484031841065615e89a082df05bc0ca838d05820afc180868d0cd6290c50686df24864eec1f692b9146e22c43098991104a0daa0cac16f0602119434682bf06ea06542c28595075e0cec20986b926e10ebe38384650d1a19ac51893710b8a1aec430887d106221ac8e4419586ea05bc1608301057e065451884650cd60fac1d78a1b1c4e1484335882511fd0fae232868d0cd612f462a882c875f103c20a8a3d075e22c4a0593e1146d0ebe346866b10d61ab43098e94832b0dd4296830108ca0afc0ca855d075e0cee19d84ce875f19ac375845b26b222fc4358b45047e11943468831097e033c25e84110082209424288bb0eba104ca0591cb0b16140a0cac3af14222c240ca43af86ea14841d743ab916222fc1d543af86020b0492c84650cd6287447f891b104a458445883ab94ca4a621bac2c102de11ec283830108ca0afc521830b0e120dd474b83af11c628921bac47b0b6105be15f866b02de20ac443988886d764549c4416f86d60dd40b7830b148e1c0c38882c106021a3415f83ab1476228450c8b972c1e031c18b81268757119434e860b081e12f20b7c66b0602184cc0c836b06ea0b0423d83ab2c1e05ba1d5ca191112494c9b48a2486d70b0415f83ab06d505be2d8816e87570afc18082c108f6141cb0787070b62170474b89dd075e0eaa1bac2c106ea0faa1f6c66b0d9e4eea1f5c2bf08f6141cab08c8c879f074c4c043b5a792481405743af88ca1a34335883110d621f499f82b506050eae43085c8873b1a344c899b7117e20c443584bd3286103c309860b08650e3e4c281d3144d0c0618089fb071a04444fe438d857e19ac39499b682df1c445238b971d424f24795816f20a20df618b870286eb11ec2d9436b88f6347a180c2bf13e220e44f942bf88f6276215ecb6f2aa5011e2dc842d2c0a011a0e9c0b3057a074c44391610329074e05994a501ea025c05982bd0602184c33682dd03a60c0c89289b5241627bc1d488a53096085c3cf40f78e4a03dc0499572857b63ac45f920b0f9619b416e86eb08b602cca5284cf09f213d433682dd0d160ea412d9908816702cc07a83ab15e9051e17c856a81670af418086130cda0b74345819b06ea22fc46187cb24161d941d480b3057e528c64889c713621c4cbcb899905f22e5c12d82c913da051c4f842bf8602184c15e80b307520dd44618765117e482c3e5819b0cda0b743458c910d6a1c4c4de9797134a0be45cb8a071442096c16481478c7e0dac1c2856a816702cc1ba88bf0d16482c15e85b9028e26c2059c375117e1a2c905814706ea22fc43583a90d164aac277920b057a0b744d8825b059202ccb618375117e1f2c37483010c2a066c15e86130cda0b744dd89b90be60e3415f43758d160c0430982bd075249ec32c94a313610dae4fd94a314750af615e82730f8a1cc40a28750857b19b416e82bd06050d7e17c8b968617051451743018cda0b746cd82bd96ba221a03dc07b146d09d613a8a16850319a4c85961b11621b1ca4f4275857a272c50c828104ea26d215ec30114361d3c50b82db057a14ba180ca170d16272c180821b130663fc4da4301939626741cf8c6b13690b2e05c82db0d1a13d418188870f9e20ac90c945685871a8462d42bd909a267400d87ef059a0d7c4e542818cd2679213ad1ad262d0996b8a84a4825f0c0c09788868437086cbf594050e62254212bc65f04e9086e4e581f314325b244da41f393961a2c508819503a622ec4da920b10d6460c982801905b6260c10e99452dba285436285a90a5627fc5079841142507be4ce8c351369074e45f8195a4f626d20c4c23f298105be3f19647286902561fc88f480f7289c0c4816f012a074c03d8189032a02543a886850a2e176c5c185af1d5e43ec1c782691646199c521868f05b65454a03861530c627f204ac07b032a02540b781ef0cce1c3c59189d71462270c13482db06920e841ef83c9147a20047c6886b060627f20cac19503df2c8c5204195851e0274be382e1032a05bc0c48b232b8607d433985db0b9628f4347825b260607bc30989fd2df2480c6df833883df1c2c6ec4195832a05bc0c48ec51321074e6b78a410cde51c403e88b303de2a520caca4b00fa26420b7cb8d135601f45278189291e215c3b29846825f1c2c235887e821f1fec161409d8ea20a3a04ac189294a) (ReplayFast.packedGroup 6 0x103427995e68097039422b81630a9e02b40394007806e393c02f8e5b08b2395c0808dcd007a012c2e885cf02ce001c6ee80f30106360401580d500f21d543a987890eea02c46cf80db00e608b402a87691b7610f4ba295331e1e3952058c1011b9a03cc0ce814c80ab173c2e881011b9a001c6ee80f301063604015803d00f21d543e08e5701aa00dc727805f1cb611640258069045a1da402a844b1ccd020e02f955f1cb5001e02f8e5b006e393c003854b1cbd001e01b8e4f00be396c22c80070aba5d72003c1011b9a00dc727805f1cb654ec6dd80ef005a395c01e85d10b9e020c44e87970f361d5405881211caa590cb91867d000e04946c097ff00ee4e6c6cf4125806e393c02f8e5b2a7636ec01684591cae04046e6803d00961dfcac4822d1b3e03443b74007806e393c0808dcd1cae017c72d953b1b76020c0908e552e4611ec1ed889d0f2e1ddc3ce87bd0ba2172c02b844b1cce1d2caa28e1d1be207e400382730a663602090c5cf0b9a15c2058c167024a568c6cf4083833600dc727805f1cb654ec6dd802d02ce395c0808dcd007a012c2e685cb238a360473580d50df21bd40908e3a80bf529472b80371c9e04046e6803d009617442e780b11b76397c661855100be56546ee8d8101da00ac03c8755029a1e5c6cf81350106398a0a6c0d1006e393c0808dcd007a012c2e885cf0eaa04cc3cb84b5097604d472a855d27a102c601b8e4f0202373401e802d01de398c058855d0abe020c72a8d9f089e4f4426d91e701a212d4099807700fe36046ee97310a6606b466b41338ba2173c9c94125806e393c03a80772e723602058ce6302023734077802d089200dc727803d0ba2173c2e6889d01621e5c72a875500ea397cb9c8d8100ee01e46cf96831bb9020e01b8e4f020237342ae855f2d8e395202cc03700a6393a01bc03700b2396c2e585cf088a020a090ce670482030a02cc5cb0b9e00dc02c8e67088e020e1fa852d07e611ec2d68e5e80b31bd47354055820237342e885cd02c6020cc308e3b33f23812026c55d08fd00de40987c3006204cc090852d006e396c2988dbb02be54d4b4c81251bb900de40987c30266201c3bc87f9101600c40808dcd007a012c2e885cf006e395c02a80cb01ce036c07080591c3a367c6c0804d047a08dcb7680771c0a38ec6f882730ea630ac0778dba80ab202c0188e6300aa626201bc16710261f0c09981210a5a202c40b8859020237342e685cb01d21174039975d045a157430f8f551cce39540f89861006d04ce0808dcd0b9a111422184470876396c72b8e671caa059c0748acf03e200de01b8e051c7608bc6f841218ff21e4c4058817006204046e6803d0ba2173c2e681211b7603bc0d090110ea60c1403e81331bba05346c080771b3e4e6c06d84b5083239540e08e62829b04843fc8793020237346dd81a10b9e00c4405803d0ba203bc3a99011060a01f40998ddd009656242998d9f238a059471d83071be20a5c70e823d019e0162099cdbb032201fc6c0800d1b3d048640580310202373401e85d10b9e048407680f90ea6377403f80791b3e360400680551cc50496182880b0f2a204c3de81011b9a00f402585d10b9e172c079875300fe01e46cf8d812dd60034139819b036a07f40998e491be20cd41918e3a824300c40af87f910160484731812500ab04046e6803d0ba2173c0d681b71bba367c0798054824b04046e6803d0096420448180cb1c3a016411e82371c760c8c6f84101824a50ac08094e71ae214a436d41258366398a078c3db2a82125c9c5860703ca130c331405580fe1d4a029c5511cbd013611882351c3a1d2c733404b80aa014c2e785cb009603fc6e6814b029a36ec71d977d02da14b43df87f90329012e0258e3b02aa05440a68e5b1b7637349ea8e6280973774026804b0ba2173c0928dbb02a6052c0788e5b1b9a07ec43d875300fe01e46cf96ef1b0107ee37d8e6700aa014c2e685cb0c3d049602a8d710b9e1734092881903f63734b1d96470aba0c5c20d8b9f1ca907ee0a78e5b0df239aa092c05500a6173c2e587b7101a0494b2396791b9a14b40cac14f07ea396c2a78e4e824b17442e58305064604920b6c5d10b9666044348305024b07ec6f8401980320494627814500fa2fb498b87f310ee05b415182d505b224f449f8bed109a35640ca8d531c061bc4bc8920d2e160d3cb944195909a35645f6852b03290a8e5f68ded1aa63d7c3a7852b1ab20656bc88d4c82db2fb498b91ad0ff60e6c80d41258032051403e83bd280a2fb4c6383a1054500662dd814500fa00640b6803b024a2e6c3ed8bd1077a2fbc29085f517ba19a41dd816b09ad04962dd814500fa00640b6803b096a0b6c1d082a3032a1a741678ac1109a0b6c3478c510cd214ac62586dd26424c3c42a88b1068e394443583e50d0a5c1412c86130c1a049442f42cf8d3a0e84c0988b1022256dc62842a3828a01f43ed83bd05f25014271828785c242520cac3a105b61ad41fe83df043a184c625874f0fd105b616d8f5f119662cc5d586b517360e5c17083fd07be184ca358c4a803304440a2816d003260fc69c401985b60e6c13087f32416006410b8bef222a355434e97cf054505b6021866933c60d7438893171c6a2e5c1dd86df050e1e8c5ee4145861605145168669032a273c783816d0086))))) (q (q (q (ReplayFast.packedGroup 6 0xac7c7814b01de015e08b8119060a2c8a022d0ff008a2c9c8744045808a01a487a80411f9200ac7c7814b007a10fc2af805700f203a403790e70a0e11ecb2084ea80af13bc03490f500563e3c29698bb0a6243ec24a80ad30890116047804100d243d47e4807521d2157c25a802b1f1e015c074814b007a01e403790e723b6011203cc02d298101d626490fe80af013403490f50b12015a029c05321fd01be22b80ec80a701a487a80530872112457490ee80a701bc874808321de06dc95680db1ffe01d425a800d1dd602c4029804d00d243d40158f8f00823f2407680ef029600b401e819100f25adc05a83d30ba501d606d806921ea01047e4802b1f1e0324a90802100ea3bac7cf8121016202d4076c22d00be059403940b581de052c016803d2e4e0862058c0db250d020e03490f500823f2401584d1036e54845748eeb08ae117cc5d808280df137402cc1b726c5014e03480411f9200ac7c7814b21ce62ec2408052809b01a487a80411f92051402c90ff0abe43a4026802b1f1e09ecb41806e809b010487f8f471f92027c02c804d0289027e0d1807fa8da438202cc06921ea01047e4802b1f1e03bc0a5805700b201fc116808f0b1e21143c58119060a0aca03fc05700d243d40208fc900563e3c0a5802d1b39016602b806921ea01047e4802b1f1e052c016803d0662430c03490f500823f240158f8f0296017c87398bb0b1e210c42287950f1611dc1a5959e80af01a487a80411f9200ac7c780ef0296015c2248445089a10fc02c90ef21ce440487481f1218601fc09b879d0fd6027c98f8354813f58e424a90fa80ff01047e48e6f066e03c482c4069a1fe4ab47ff808f236a43bc0158f8f02ce01a403f955f1f3d01fe7ff80411f9200ac7c780ef0296045c13b87890f4203d40db81b91e8e438403f83ad02fd01a60208fc900563e3c077814b007a066c0ce819f1e8e43840068863272e51547758f9f09ba2eac86180d521d208f4d254009887a0022015c0ed013e02c47ff96a90196039c5d580db1e8e0384775802b016a43d422480f3096a01ac25d90e9085e009c03482b904464162079c0411f92067407996f30f061e64b9396d9047e08c48748115a20247d482c40b1816203e4cc090ff28da2d1a04fc1d1013e02c60d690fe813f3ffc04f808f8a5a023a04fc0b121ce01047e480f3016a43d4222814f0aba027c97540b5842202d2076c16921dd02d67378c74816343ec2a88e6f1711027e0208fc90336067484080db1e8d023e87d94c50b5d010602090fe80df3e7c7ff40418366203c0d98041024a3bac06a80b521dd010602081251dd5010609990c321ea055407f81311ffe05640d9804121d215e40588181028200940768f8f2a6243bc04780530902439c037805f2d6d023e01590c321ea055429698bb00de5b1c02f97231e8e1da423d9608808303fc7ff8079005604cc86190f502aa04c40d98041087e023c6e2876f0ed61de43c788592d66027c139847b026a14b43208f8f317638e408a9031060a543420582432202176c82c85fb0c3d04d609990c321ea055421f802b0082023c3b7878f01fe3ffc0d995330c823e3a047c0ff1ffe01e40988133218605640d9823d0482190402f908d2202048404790ee826706cc737815a826306cc3208f8f1ffe3e7c092c0e10305048687398bb0ef9040613987c480bf430c11c805f206102c622480592a6243ba056d1b70b69020e8739747007a4404873855f029e11048ed8083211a11040158f55008a17e42fd8617096a4164a608245019a3d1a041c4410056034c0c440778aca61ba02fd0c31cde08cc11e824120b242348808605004a017a037c0411b665b1c874406386464f0a02fd93b2a8a181417e811d0651016621f844521d20f6c87340538ef654ca01bd381006e100c02986d10aae118436986530e2600bc2d4867d1fba11c437d96cb0b3a015403998a501b2139cb9f982b07220ca2029c037005e16a433e805108e2014c037806700b2081441b859d094e227c13c805f0d42198c137839080bf0164029806f00ce20dc017859d0e0216a43a8405980a6019c01785a90cfa100c7ee938100a2639c1238243003e470c17198a5098a131c1ca8f4280a7100c33e93811fba014c02ac45f0a0a01ca029c67d08063f749c098a50c5200ca01bc67d08063f749c0803708be1414025c15f00e500de201867d1fba629401b938101c218a4d27403780ce047c5ff91c2805f19f42018fdd270211c4258929f01ca470c22f9a4f003e1674bda811f0ab5001e0e8819b020237340298dbb01de015472d804b1cda1e5c00385cd005e12d40318e550992398a017c5cf0ba204046e680531b7603bc017803d0eaa00dc727800708ae14246c080771cbe367c24a850a80ab001cab1800700aa367c2688e6280ab017c72a80591b0204046e680531b7603bc0178007006e393c01e85d10b9e173406680770eb61d543e18819010612d4099841f00aa10640988e6700ae087c0b380e920ae3812041d563000d017e01b8e4f000e552c72f4059806e393cb3b800680ab173c2e684410831014e00380371c9e01645a58e5e8097157400380371c9e04040258dcc805f00dc727802d1b76014c017404b8abe398c40e8e54805f00dc7278007005a36ec0178df10056360402580e5093217340cb8457015a) (q (ReplayFast.packedGroup 6 0x248c07a4049810626b403f803702661b74041939511524a348d6917101ea01244e14133946e27440c9825d01ea05e48de8364810700dc03f8083146e27440c98fa301e9020e03f9321115222d48d68765260a275c4e9819305ba248407a407f80fe020c0998135028225ec33b8717138e00dc09b89d0828304d409980830282050c4bf8037292204dc4c44143b43a26320a0c135010619dc38b8141006e074c4fc4141810604cc09a8677026e1bb40a08761142505062908bd100861b846d38a32826f1b741db8538826b04cc3768083130a46e43458a22826725e40e989be810716a44c781d3147d01fe2d4807f131e020ca4c88bb23065dec4e040838b522cf403fd6c9064e25e2021c083133202a44ca80431356267c34b807f0e7104c692d8f988153267c0418999008626ac05489a9343a269a054c04313560ea40418999133e25ac941920b1176494c98e965302d6097c15f80f5296625da041c99f008626ac0a28083133a1bac28c93eb10b602a49c3899a8153010c4d5899f0106267428c81310dd64fac4548699277a491423488bf132e21dc2d489a92642268c9fa9381134a184c90689928107020c2dc81d0806f4fd401b408383a2020c06e89a5008626ac0a292a5117e21dc46087630b8e1614b6d840f1136184c46187650e060d1c4d383a91491020e09880a9134a498ca51808315a614842d7808f0b5902a602189ab254a22f43f289930dda04ac05482f3076208741a240a9808626ac4cf92a51176494c45e87e5132604ac0cd88cd119e1bb41db821d068a1b2c17b82f501524f7a06ec42d01ba5b6a098c043135649c44d38043135604cc4ca81351352267c1d5886b0bae265c334868b27d204c46d34135934e010c4d581d3330625da099c043135666dc03fc8bb230601fa098c6dd133632944d1407fa62e264a021c99f007304c44d3874f135219a40a2807f133a00e4350804301ea248c2438995132e316c4bb82dd110a22d43b28921132500e6098874f135205144d38133133601fc4ce8999007213c4cbc86dd10a6268c4358d35270104ce098814500fe26743a789a7135266644598763270d04c60e8813118222662098c145132601fc4ce89a709ea1a3409989a5026211ac4cf4133934e4b0c1de8995128e04444d44131882a21d46f1407f934e04cc4d48145026201fc4cc816f09ea265c9ba899f1982266a099c145026201fc4cc89a72afa16ec0994131828a01fc4cc899f134e04d42dd874f135204c433481270d3a524c063899a826b01fc4d3899902661d3c4d4413381ea19a416541318b760b944ca8947134d01fe03f8997134e25240a2407fadc21d3c4cf9719072e26a402180f500fe26541b1899280ff16dc238804300fe2694161839501e60b844c9979b043a5c82092c9e902de28fa090c2e11911045e308978d0c1903c6078946d22a904561708bab01e70b6c14440f186861cb41c280f0801b022c00640f1ab064472076d061212e0ae47a640df8e1a383206cc2db16f903560c9822a819f0e841fe40cd994e092a064c193058d02d6368877081631c4c0a140ad88e6574200cc019012d027e21f828281271c4c133408f8e1e3e32041c0dd2c0101fea519263049210b406e869f09da088c92f80672d9d01e637887e080eb596c806406f96ce45da032c0651c29017e2b287e680a7166c2ce8072807305bc4cb400d8072003403e805300725baca02806f00ea00e4b75805f05265c2434284d92d3d01d602980392dd601f4a02969f00ea5b9cac1407580a6446a030c65d00ba2e5c6ae85aa80bf00e400680392dd6014ca79806100be01be38895831cf1018601c969f2dd6014ca7986a12b06436a02fd7092d3e11c4b75807d01b2075c968815f1c29015e968832880a700e40da800c809b361cc978c44807300e40af8f50808314845d3403983a2036c01c81b51f26075c96897c5078a533cbf340398072064406d81d1036a075c96894cf008100e606d8ec91ec601340e681af1f5e00e402b404d9ec63b240ac81671f5e12240e8803982a6042c04980db009a27940c8819b036a01f4b5e8ebb060a1e743f581d702ca5f141e2835500723fb411c8fe51fbe0a5416f404d8216024c0c8805301b6013475d805f1f5e0cd496897c480bf0304029404d836a013202bd3330911014e049810b00a651b480a40538216024c03081911d76015cbe283351f5e056402981d680af024c0858ebb25a2024c073924080a7039c1a9404d81b650fc0e691c102b25f147d783372eae3f92022c1750399010676c8eef078a3b7a015c02b019639bc0208f4701a2033406790ef1dd6423487f80452d622a72022cd23193e0a342464041808200340db90fe808300ac77580d521de43fc0db84d12512037a015c02b218643fc0298f4725a62eac0e881b905764382015c02b00d2015cc5d804d21ea161c02290ef21fe11240208fc91f1e03bc016834700be105c03f405780823f240158f8f01de052c02b806921ea01047e4806f0abe43a402290ef089200ac7c7814b005a00f43c7876f00ea430c3fb8233048240c482c910103be4e2a03ac0411f9200f40158f8f005a052c03490f5008a43bc224878f0ede01bc2af90e90aba4b4c5d5823f04620452037c06921ea43fc0298f4700823f240158f8f01de01bc3c48795013e39b2037c0411f92) (ReplayFast.packedGroup 6 0x6762d78751331a148499c93a91732129a0cbc5b92d86064c8b390fa81ff16e479385ad331a04ec0eb85b901b60384b0284270b5a66345cb80ff0d2a19740cac4e90cae4cd20c8c1ab21b9063e3378a328313195c3238b4d055d060e18986da830316c400885ae82ff363cbe394eb01b105b60e8807d02da211c0d5882282db05b40e8807d03565fac17c837f04de097cacb83bd072e231417080bb21120364a0c97c682db074403e91fd05f2015ca0294610cc2195cb8a8be12c6a09940b6863102f31c3c36d416daf5a16b41fd8076805f00bc4c041658de62024b4341639d6e05120adc13700aa4a4a06acbf501872f7c0b28a5d16822fe40b1869d0bf20354482890702b62ef42db8be917aa121c5d7816d17ee3a9c4918b9d18b6262416e8885115622c445488b3116a13f4435928d0ec61d944468b0d07a218e43af80c3052105b65a0811117f1056e5f4846b02ca056c52e416581aa2d045fc85bb17aa064c5de8be91afa2f7a0b1c0d516822fe45f9868903a2064c2dd8bbd17d22f7c5ea84f5082a11ac25e882d24a665e206acbe916822fe4abe80d50e9e2fda06acbdf16822fe46a88bbd01aa19a44918b9d296e25244c482c3175d056e27a92791375015e074816900ad0546330826f04da206a0a7c837065105360708ce882970e7c4bd4141872200aa09fc3a90742270a022c165008904d603e80428017212442287bd0f16002c0fb40eb881257f4203409f8d0a123a022c07d0089019e033955f016207440d880eb2fd601f41de826906fe019c0c7809f093e493415f852d009e05142d690f32a7e161c25193890c46285c4da8a150c26033a04fc26903a202c40da81350d0a027c155413584d203acbf5837f00ce1c4c5b681350b624a4209ac1350b66455209ac0b103a20ef43a840eb827e02c603394f32b120384134915d013f4d6c7a14083849e196a033c0b100ce03aa036c49d0f1a027a033d4952c161d32024cce519be5e445e0402f931a00bc4c88049028a04d44bf80671312020c1f4814100da263a0a0c9890dba373c9538613339210ca041c97f028a01240088083131e1b74cc584f10b0a4f244c14067826a25fc0a2802f13220124008840327020144309813708ea052cafe814100ce3b048e684aa8297263c87e9045126222242c29253279265e44c14141880619f47ee80512bfa0b0449784c0826f4e04201867d252612c422f957e826b00bc0998990810700bc4c8806d8e9e4dd2017c98d009200bc4c790fd00da00dc38b897e80db2624017898f0dba2634c538da6805f0044340802f131201b435c813480db0044024898d0d0257f401781371312172c4c695fd0d021c3c0248011028a66dc45e806d2842045c4bd81f30a320502036c98d0fa21cc4024801100860e2c0a5898300da3cac280897f01062ddc9ce87030c0611ac27a839c829726240248519029904de4c48003130663ac28c88bd026e052c021814d883a25e20a5c9890b9650844bd814181be25e209bc9830dd6262409ac6bf0dca010ca10951b12f500be01793f5131500be9c0861308064dd4008802f0dea25fc9e4833d1305045e5cb831b1e55043612181168093012408a4083871a0ed2024c9851446004402489f101060e3a064c6ed136d020e3468a470e9e051451282dd09ea215437086dd0086287c2018051040a156ca85811f0fd901264c28a230cda00dc50f807f144e1d3c51286dd053222c445a886b0eca01240a2407f9446074c4c24049809226da008c5a9002228944c2867700fe289c0a289b7110a22c445a886b0eca288c024c98505ba0c0c49089f1032603d2008c0c900fe270c064807f00920d7409b863d0e26020c4c88b9714361bcc28c867711de23c43858145110a22a445988b533124a343b1876513fa5a1c4468b0d006e11bc2368a370dba4df4c8e82f7021a00442e39885124217241a69732819316a4024808306ba04dc31e8bd10a26138c29f813504b619dc0798547110a501c45887cb04fe07b41958347110a22d43b294b7078e26fc06489b0826b03cc4c68983026a19a43479989116a0a444bf87650c26064c38180f512f20d1cc4241378106010c09b89790226263209bc083008604dc8c688b50eca0d241e34137826e020c021918d116221ac33b8145137e0b741818133136104de2d4839501d71d4401540838092020c2d4807f148607441ca898f00860514b0a83bd04ca27ecb1a982b147e084c51a82dd09ea0ce40fa80eb2051020e2d4898f00fe290c024835d028a18f42718a3f14320b7487e81d12c2a27ec25b9978809316a4024807f1486020c4fd813383260742041c5a90092263c041866d147d020e4ea89c108d61a6c3228391000d012609980490b5204dc0a0808312fe2634334828102871af4a034083810603d42dd83910736663417080f3036241f20a0c13300921c2c03f899113fa19dc12e846b14821a34ca841378092051423d82750a3204dc45888a911661f2c435928d0ec64b9c44686430c6618e423788d711b225fc586978913f20b7496595f325565ee411d84fb2a4904de4428135ab6e2632099c04900fe16a44bd89d7138e04cc47c8274826711ac388897b0a5a15742908c95118e18f48c683931162001c48a408384ba05e48de917106ce496c35f88b32729012603f8037292201244c8897b0326))) (q (ReplayFast.packedGroup 6 0x4804b14813b29fd0186ab08066808f002c591804700161a0c3a783b926561c841ec815d04aa01842dd8f5f06b61762030d4a501e9011e3878b970016074409a806100ca0854373800b00fa04d438786db0a26289c38499b7136e22f445d83a506921bb417687e50d9236241a089cd143e085c023862100e10196005813500fa1c3c032807b0db6290404c89d7070e011c8248c2d00e3061c2d54065801604d403e870f00ca23cc8d0807124b628244e4868b1366487436d86430a261682038c51723424d5ca4c925b117616848c1864315d626b2032c387282e00042b4804680c316b400581d1026a01f40a286830e1e1cbc1c386db0a2601940308a4113ae20d44f5406180c227141b0839f26ae26ba032c5ad0d061cbc1c38a27139a0854177839f0dce0324366406182624d9a023c26908c5004e51193df1481002e0e883892dba1a0c387806d001e002c330801300c216ac1ee84730db616b4b5a831d2d95004e33083892dba1a0c3878021011211d415885ad0a4216545cb83151ada1c0cb1c8d72801f5fac0c388c480175d9c3a796dd0712002c0a2801300ea1bdca35800f0d0e019425780472dba16a40f481452ece1d3c0388d3b17e233748e992c530bd01c60a2871f04c24872032c70f18a62e6c6208c1f0a6e144c47286db2bfa0c5c032400faece01d437b946b001601c43a783890d06003c30680b518a6313c35a8dd3189501d600580710e1e0e2403697670e9e1a0c03a8663001e096413582572eb20094af680b518a6313c5cd86b50dda0b6c4a040b5aeb212bc86e407580261c3c05a807516ee02da03ac0b50416002c0a283892dba01d403285ac80eb0e2419486d9016a082c38796dd00ea02fc05284a3014e0184112889911fa1c0cb2d91d4817f5b742d4838906521b6405a820b0e1e01d40098683292a02fc2568ec10fa6593c38140bfac8602fc2cb856e817f20cc2bd40b784161c3c1c4806d2dba1a0cad08d6d0e0609e4b4785ab008216b476080a5095902d638796dd071201d471492272b2101d61038b8f2b220cbc12995a10e0501c6387838900da1a0cd0180710cae47ac11140718e1e0e2403686830cc609accb28257004a57ba036c027003e0182009d7670712004c1f18e86802716e4bb383892dba1a0c387801328d6011c2d4806d0e0631d419782071132029c28297b32c0901b6b6e85b90e1e1a0c1c49767002651ac023979d0df201b430040478e1e16b4be8859506fa2e5a009d79d24c616e437b86f5008d002ebb383892dba1a0c387800b0b72004c37b86f531a2498cbce80478c02008405f847904d6011c10597632b7e1012023c07500e2084a009d7670e9e002c1c4870f29463a1cbce80130e06165463a80471d79004ebb3800b0b725b74341870f0df20d5c1ac8601017e11e405a84cb1d4216b400984cc816b0e24b6e870f01fe01b605292d3292a0aa405a831480cb0054be8400b816e5d9c3a783892dba157434182730e1e019428385ad326214b42908595172e560c1e0910d001656fc38193c520b601b41038d6d1ae6087435184b280db431411981550a5a0c1419790330aa2076c0fb91030f7e1114ba1400ba21a0c1413986f706ae0c5c18a946b2226088c7c8903300da407c0a9800b0b21084e979862d040e5642032c0b70e1e0e24b6e85a904520864bb3874f0d06560c1e081630426087c3518cc70cc602d4135806100ca0c5486b83892dba555c85282a880cb0e2438787031d7a0194d1295c11dd9084e2cb821284530bec6ae421fadba16a410c976707121a0c387821d0dee0d5c111860d0c1e10ac212964300c220dc052962f29290876381862504274dac86b41638e1e2e2205bd7670e9e066cb6e81390b5202dc27a84fd09f6084c0b18219adba16a4bb383890e1e645c4f194cf174d084eb6e85a91226306460e8c271726145c34583a50dda49ec79291a111aa4fac45f858d24b6221c90585a10c8618cc16d82c9238e6244a838bc90f0502deb6e97670e9e04e42d480b718ca086461140b7adba5d9c3a781390b5202dc511821d148102deb6e97670e9e04e42d48213016e344c6a4985f10ae48842f640b789ee3c1449a821512660e7c94180871176230446191830ec61d942e383cb0b1a08f463682610fd602da09cc139295d08764fc929d141108666188c450a1a1bb45d0421399ce308c7828cce82c708440b181c5178908464f889fd13da26c4c2089f482c70e7c32681c5177104e609c894b1e0a058a0fed54f078d07ee0af96af2efa58aa0fcc3130e0107d634684f505ba201495541af942e06bc50d41f387360e845c941e59b563bd20efc2dd04e203520e6c68911060f52080c74f0201070633d81c12e462aaa0e0c6230c1e090c917410d80a260ac08641b185de33320d7c1d31305068e03f8a2683435fec864419782de053a0cac3cf1411048e51189bf024627e20a7c9eb03a625f2060c3891d7902f638d871d0d7a1afc31a8e4706cd01be06092db036621cc0ca83f0808f013cb5885b9033a3c9c02380c10329011e02785b92d62067402382291e4e053c9999629017a01bc17c83c10119053e2dc8f27331a2e240cb94ff017a053a0ced2db236a53fc02b4195a23e109c2dc857702762e7c0d3805d00661a540ca4197a23e16e403e8f27032e03fcab8819d02da0f040cfd58321b9) (q (ReplayFast.packedGroup 6 0x1d3c09f801280c31e1425e40138016004c01281a28027011c3a781450026016c9b4925b2342121c520405b8016019a009c0130dd6002c079919d0e6d004e02380130aba002c520899105ba016c03082e110ca424a030ca410d02002c38780112bfa019484b90930b7e1bd415e9099146e185451e869f2df230bc305808f23e20e2c26484292b1e4c1c6508bbb00b9016e005899114820b740a280130b0e283400882868027051403080132342496c9b4800b00b6506403a405b80260514a0c8071002601848d0925b26d2074c4f386810e5e1bac39b81d11176460c044807f06da016a03fc64303a601fc4e94089802601848d0925b03a6074437587371176460cb13816b04be274c12e807fa56626fa03ac02f12f901c603081450026468492d85190dd64da456b81450b0e1cc400581950022019e0a789e680c3004c005807e8027004c51380610e9e55f451140618026289c030806580160b82030c7410016137c4c24013802600941e0855d028a002c4c882d102d6018417081d10336290428c835d04be270c2968587105213f427a8065038e072403886f900ce1c941c29079069202a2033d59700cd01c679a87811f75019e00582e105a25cdc37c8223268d019643290ac80c3002c147404780160452009c5190016168c42b9221002600944c8941d13ad0096005874f0229004e28c85a310ae1ecc0128013077a03d40d289be8027146400980258a3205142d1885310d61f2c2ae800b0d1e03cc17080250002011c099899112920454955814f09de03dcafe4047801610c485880112c16065a012c1450b0e4d040a2400b8016011c012816b00c20e1c03281450112026403a95fd0002161c28a801300ce01c41e181c3037e02dc51396871052214427784f5108202d44fe40b7a9d663ac8638d57117a13bc4f88841016b46bc2724071808e0264030802502d60194005814501120e1c03a95fd0002145400982690d065014c4d80a905d60414373807129d6355c44789f103c62882038c061070e002c023807100ca0514044809900ea57f4000940501521b9cc4d82eb004a05ac28a8587144e270c385834902ca390437c8e7481330194023813e8113286c50b821b03dd01d60328145008e01d45138a231a2e277a03ac065028a00940b580470a3253ac009894913d50196030838700c9018602383c12b0601841c480251ad6062a030c00b004a062c0b5804700c101c6012816b008e002cbb394bd0316018609a807d04ea01c4c7888f30a3206c44eb402583a201d403e97670712018402796b1008e002c341870f2ac24ff401283590dee4b446ba8033078251ac06d944b0552119cb158315002a154cb469442804b074403a807d0712018402380252b060f04044955f09a902260e8807500fa0e24012832905fa011c03083c12b065d9c4f186832ac24ff4005804f2d621c3c381862d0c3216fc86e402583a201d403e956107125b74b5886832d4e05a415782a9041602242d48c972b2a0094075408982be075c06d868303a201d403e83892ac25a9c157826b289652540b48061008e002c00a84e9078258ec062407583a21a0c3878075026a5b741c4956127fa02242d68099055e0aa4135812d0aa61b6a04cc04f2d6200ccb53835901810226005806103a201d409a96dd0b520e24341956127fa5d9c02796b1008e1c3c1e0822302c603041ac86f725a235d401980e901b658ac7ce9495289616fc64b860d124901d603a806183a20e1c3ff806080eb01d40ab8f9b135901d602388f313ae5b948d687fb22fa270a038ca2702ae273200bcb77002e1b6a033c0470dd65d7a023c74f109a1fbc005804700fa40ea023c00b00e2006c1668347028a2134021874f00ce4dd43f7827507721c3cbbc82db139a27245d585190b0e0a2c41480470ddd01c63a7806726ea213402187ef1446274c50494a501ea30447d289f880cf2134021800b0fde09d40338a2313ce274c9b4885724425b92033c84d0fde1d3c3c885ad008605141bc83472ef225244e2406583a201f4788816c808f1a840b0400b822201941e0800b30ca02240338071022201d492580650016074403e88f3008e5cec09a86830e1e1c8438187252da20dbcaf386272a7e558404c88f501f640d204cc0670d060ab4b4f88268113019c038811100ea492c032800b03a201f44798047026a1b64341870f01120264381836f2bce189ca9f8af70926533c5db409980166192044c11100ca0f0203ac0750222019400581d100fa23cc023870f00e204d436c857f266232ac1ec94ab0df20f041ec8af726b648040db8fc280eb07440d980718222019400581d1026a01f402386d9024e01c403a998d008e53fc2cc8453081e019c08880650016074409a807d0e1e2cac0448209078258aa03ac40f0016074403e811100ce019409a80470d0604f400b8075011206f42fb408991e6051403d8651251622fc45d883124a6460c3718aeb0422190c25e84f50246282203ac00b024e019c79585a92fa268640634067801607442dc81270222019409a807d008e1b6403380718af6160c1ec813d2956005c47983c10df22bda033c00b022207442dc8065008e108403394ff0b321c3c59583c1009e58aa033c421084e0744032804700161a0c09e813b002e23d4027956100660ab2032c1d10ffe011c1c381d100ce) (ReplayFast.packedGroup 6 0x34010800103a216ec2dc800b2f8e363c32691a124b600940bc851325ce308c16e8abc804b004c0068021000207440db92ad009e002c17496b10db20bec111882700b6150c3b9802501c22a5a02dc7251649011e0068041804207442dd9582805b000478281e4801b00b401081d10026002c02396eb01b606a40eb92d12666057ca7f832900820004392800c808f074401681cb2b1a013c00582e90222560c11180ec808315d4000402d805a0444000804f2d62056401981d1034e06ccac18ef0805b0084088815903a21c3c00981b300822cdc0cf4021805a011c010402d82220f02010c021022200040e88097005e066c027800b05d25ac401698b7212e04e406b805b1e9a01947ca8067034e39fc7e7911b085e16a488493272eba064421e82d70e4a108a033c1cb0d863bc2032c04f2d6207440fd85a92235016e00081d100165bac06d81a92d523bc2016c021022200040e8804f00160ba4b58801300de425c0bf816b039658acb75815f1de10086088800103a200bc027800b05d25ac438792ad037216fc010975d2abe213cac1802d2fe2138484a402180421c3c5c480470002013cb58815f006607440dc81110b7e00bc4278015005a013c00582e905e24252016c1110002002c55397c701b2363c0c68070804307440d981b9022206dc956802f009e002c17496b10e1e016ca74972f01c24ffc3408021003e4b445bd82232b060fdc01680650b522ae2032c00103a2025c00580d90b0e363c08897c705b63c14618402d9fd63ee47bb90431e62423c8489077005a08cc19f80d10121016e00081d103724ab40238ebb1ef61c9426a40478222560a017c0e925a22b7c340804f2d624b6c0b491b526d60744009800b0e1e00bc02385b901ba53fc2be96db0e060674316832b0a4e550439285ef1a461442023c1d12d624dac0c984ef012e011c2e487632b064682023c1d100165ac49b58193012e13bc023805b18ca2b2c61f8c4905ba19b428c8ac50b9218e4924405b8016016c6a49805160d016e00085c90d522172023c00103a25ac49b58193012e13bc5d2891d17cd00be07492d1236a1c02012c70f11a21c02009cb23000100460b692ad03725182000c0250002004c00589830002002c4c2814503a20044000800b0e1e011c03a8981172e00bcca5847d02f500be0058001130200bc03a898d02de0b142dc8300808f0044000800b008e052c4bd85172342496c2d086430c7248744bc40478002002c4bc8ef900860e140a340118002002c4c8400180b6011c009800b0e1e00444ff821500022724506874f26565fcc4f6838b06e6060c4d98513260a4b1497340118222016c0238013143600444eb807900b6004c50d801113ae270c290817905fe289c00589eb08d219e4520819700ca633451e406580b6289c38588808023016c0098a1b0a42289c3858011028a002c387835d04ba0e2cafe89eb1482019c234867905ba065c07a81cd1f9628f2008c05b0026002c3878065143601ec00881172bf901ee032805b0e1e004c50d807b02f62e5a03dc06500b627ac33c8a2708d2004c50d85210e16051400582dd032e01ec12e867f039a03d451e8595326501ee032805b0e1e004c0f58a1a80cb0514009806504ea0e14afe86c51292285a032c92702f6583ccc7405b80b6074c0324079abfa1484687807880cb010c7cd89be80b7016c023801300ca09d450783852bfa1b144da951102d601e612f81d080cb074c0bd830d00b7011c00089c91eca26ca023c079028a011c3a780650026002c0d781d100b601ec05989d31eca26fa03dc19b08f629044eb866d05ba097425c88f3138603f43f987cb24165ee4a9487c680f3004c023800b0e9e06bc0e88079070a0be43a281ab0bfd01e6009804700161d3c0d78065028a14b4021807f148201ec4e1866d05ba12e44fe987b00f228f203fc0b31de5019e4eb80891481016e02d806700161d3c31b406780b6019600581a280b7016c0a280650cf2019c03f808f14820b7451e867908d21c2c12d81cc811f0194296874f0b5a03c203fc0650a5a01fcbeb806500fe0be41c2805b0cf20514033852d011e02642ff816b2fca214441e8a3726da14ec0f6810b0a79023e0098a1a80ff016c33c814500ca019c009808f016a30fc5ed8d2f04ba4c143f9807f0d4a349a05ac01300b60514032808f0cf2019c2968099146e379497b8c651806339c98294a31bc21fca04cc67b112d023e29684690a2e1d3c9c292c30cf61684a54885701aa48840478f5f077d023e9828c3680cf004c04780990a2e4d9c92d88c110a62094aef80670e622ce204cc51726ce496c46092f724f6030a033c39708d2026c3a280990c260e7c448806681370e945ec4099872e1cc4a51874511ce120c1cf83ef00cd023e28b936724b62304398852d0cf60b1495288970cc9019602d85170a5a023c9b3925b1182010c04d8ef901aa4a9403289bc811f023c0888a40811f14b4047810100f5023e047867b00160b743a7872b175624bc8ad93a10599023e0a2805b0cf211a416e80431386023c400834907a1016e088805a811f1f2c4128305001613e4c8c84830c761a1c34483e926ba2c6c110988a8113616c087407f84ba0b7495987670fe607b4435922f0c261ada038c51908d2401c9b34067801626240ef8c5680cb002c0e04013808e)))) (q (q (ReplayFast.packedGroup 6 0x965e8802480db038c1d0806c81c72afc0e28b0280db0be403688010ffa21dc3ae93212972525c4c48ad1042a00dc9c093f5124e2b6c3098b01114e2bca036cd8f0799003e036800e817b483c05e402f8cd2199c01740298052047441040cf82d204e40a280f5004204041cd81d101d60b6c0c980ed01fa13d423581f501c605b407f8043005e51ac2958613019e03c2032d3810c46184c032416d8b96199c3d2416981ea03ac0a1c2db2ac22eaa099c31f1835045e34c81170f5622a435c871a823719a40c740f581ea251c01040f5937e008408d8021026603d40c989f914464c5c35898af0fea496c5884133804222e4511411b9482391451140659afe03c2010c1450042019409989d681ef464401b402193a603dc33489c7139a050c010406581ee274c3348065138e1c5c4e6406581ee046c35a86e9139a05bc45180648237046c4e8868b02da4fd431189c5294605a413a416f82da03dc4e9811b13a219f42018aab006e1ad4a1386e900861b846d3411b81ee1b7408d8da682db03dc4e4811b039d05a66c989cc82330274095863705c22eac06c81690915045e13083b30d321cd2073c2fd05f619741ed87f081bf0ef4a02807c80db1c4c1c1806c80cb2e4403280a1182e1bb406f8c0f0dba369c60940df8142305c03280df166a1b841d2976b1825037e03280df0a562aec33b80a1182e53c493640df8142305c35a80df28d6184ca3240df8142305c35a8abb33f622ec3ae888500c9034e17e84fe8143304c0328c0d0cd21c744598763333a04cc603408181ce55ea03fca271a760744069807f0102037409c816c810304e4069807f03a201f4050802b1d5e045a03fc0811a82346c0e8807d25de3124b58807f17ce358c10a8d49027246440508c9d2a8e36c2040c1d100fa0c1403f8d1b17ce034c30e8c491ac60202069cb07027205ba040cc4900fe4c8445a876511661ebc45491ad116221b4457866f0dba172c49b893917ce0794959983901be0f341e5808104c605c428d823d069e1d543a987890f6a04640ee819932ea17a4069970e8143074403e830500fe00ac06e80090a5a11ec0b98273070646446a085cb0dba4c8445788a9116622d48d687af0eca05e468d8c49126e24e45f381e5256660e406f83cd0796020413181710a360d3c3ab87530ef21e2408c819901a602820bcc02b06e60d1c0f2883e82e72c1c0b7c2730f8a35220b6c02b000b0f64002914e81d35aa48d8854d01d23c9c5d890f681d305b409c801b0e2205bca8796a901c203a48d8854d095607445d8801513cd05beb54816d2362153437c950f01ce0384074957903420f140b780e101d207440dc8e3082df5aa48d8854d2a1e03840748f0282db05b42a68eaf176200aa0b6d1b12d5105a63709174808b0c84022412b827a14ba002c6fd028204ac0cd816901ce094c39185b9036e593c2c08455227a3d6c002914882d32eac8aa81b703723d6c15d911c82833f5c0d99154813302246118c3b188a1b74337961c80b7016c06e408781120bcc059405b8dee1be40e881390386050439e80090b761c440b58357068e4e041a8809702d205b40c185130132016cadb816f1169016e04c81730b46021c515805a82e7215c0b7c76502e502660b79491013219cc020416f82de1ff40b9c3d1027a363caf2800a82df494c3ae85a30e3a01ea0b6c16907ce083c8d4832d0942331a0b4d4050d0a331a0b2cbd10a4203720b1c4f503e5058606e96230011008e00f80230f7105767a59117220e00147e6400180020602024c001009104960008124813b000404e415780025f0a0a9c0010c11053e000829c829700046de4149800231ca0a3c001205d05060009144827f00043c3413d80024d4a09dc0011a5504e60008750826300041c8412d80022ff2091c001174504860008be4822b0004612411180022d6a087c0011ab104160008c3c8203000451240ff8002263a07ec001138103ee0008a1881ef00044ea40f38002282a078c001147503b600089fa81d7000451f40dd800216ba06bc001188d03460008b8a819300045e140c780023012061c00119c503060008a92817f000469840b78002319a05ac0011a5902ce0008c00813300046b2409180023392047c0011add02260008c62810f0004668407f8002352a03dc0011a8d01e60008d6880eb0004598407180022dd2037c0011549019e0008bb480cb000460a405b80022c12023c00115c501060008b1c805f000451a402d80022f32002c55f0009002600085b0800b00240028b2c804b00041ca401380262ad2010d90b116221ac418866909ea586c8e486c725ad004e009802d155200940108a44805b00044a38ab6804b00041d38929156d00860008ab70cd22ac43a883bd0e3a00044598763333a4514556401389362ad2008c0010281003600087510241002ea48871c8003004c0058385000200440e8400b82220f040888021001a013c00582e92b06425a010c00d004200bc000804f00160ba40e892ad0b7616e40128047005a01048488feb010e13d40bb8cd2805b011c006800b004207442dd802d010e3802016c02d0bcd011e006802103a216ec0238c6502e62e82023c00d009e002c174802103a216ec01285b9005e010484881492122600c27a87fb17265dbc6134025804207442dd84af18a605cc5cd400d808e) (q (ReplayFast.packedGroup 6 0x45d400280d8809b0274bf58afc8097145c9738bc0808366dc54a403fb36e3192018c00d0dbe00c4c6b871a806314b462280dd001a003c36f871b11524584a528a85336e352401885bb28263462018d4a5150a003436f871b11524584cdb8d49077a614c88d400f801a1b7c0a28031294a0b4c23f801900fa356c0078eb5189d00c60068b0b29aa22a401882d300324584c6d8d5a806300340a28b0b321a34da010c00d023602a450b89f90dc2288cb0e800c802f1694b43846b1989000633e80512702100c01880010406005c29285530aca0294256845f26d5005e00b80512702093c201867d0aae014ca21800100a2080c0108565012600de59180ce80034e04010803100a2093c106801f002e100c000855b08c25cbc9b584aa80032c8c000403188e2005c01080512702093c201867d27ea100401b8203007e1674253889f0da2149413580a5119201dc0208031009900fe0398055014e629200bc0512702093c00b803f006e1924025404d95aa033a020c4cb09a6119c44a403f8c524e02014c69d0219005e00b938127ea55dc0108029007e03e45bb80930e22033c2df807d009a37aa01fc0510406100c425849100ed00a69c093f5002e184c0148b03162e2b841848af8805300849c093f5002e184c0148b6b16e62e141848b58805300a40289381004237540f6810b001a1b8433b87130db6463428988af0fb20c441768bc1280e2f8a014d3f50042005c9c08613001a00a435a8b4318762b1c61188a70dc20cea014d3f50216008400b93810c2601440f6800d0e0e00a433b825d007e2dac5b98b8516b2173434988a708d6482201fc677021601440f686e105de4532014c00d15462c5c5708af90dc20bbc18892d9114d008600b8051232200fc0108547064a35b438880d11cc900868c88037002e4e049fa95770042005c8c8871101a23c9a010c0210082017c02882052702093c20180790aae02b418a8ca700a6028c0144079880200fc8c8802100a208142a980a3106e04c413c405f80a20814201867d1a4201dc32582fd0a4a040c0844041a702117c07b936a807f01441029381049e100c33e803f2b66156c2928565252612c40728052807f01441029381049e047408f856502b500869fa80172702464401b957705f21c4c0288205080619f40498bd10aca05443f8866300420c7c09b853f0e0204e439f83810063061c0e8402180a208149fa80172702464401b957701261fc4201856517a219f430d8085096201dc0f88278802f005c389835f002e1c4c29084032d962e5c5db81270126234417f938d00be1cf409c40178062148420180510b2a5b2c9e4964704a2005c0578711007e00842e1864921010086006807d026a00844df8aff148100fe9fa80512702093c1068037066500c6290840300a200c46b696ca8063100c33e8aab00a246fc2ae80512702093c201852d0b2a5b2c200811f06460c940398e3f1ca6397470480cb00620554222803f0ed9003603d80eb0082023c782808903a201f430e800c8083020402080eb03a201f42dd80df02ca01e2040c0eb00f602240e88193012217f4cb9407985c204f48584041816602d403c94a50182020404780eb0326024403d80df32f2010442b87653399020603c94a501821cc400680eb0c3a01f203cc079011e02d404483b1010e01ec1b480ea80f3529406081930122022405a80cf050a01ea02cc0591756020402c8bab05c2533c03c813b0036033495f405980f204ec3a386a10ace01e409d80d90e8e1a843a482db019a2a041d380b900b23d3a066c0b51a32038c9108a1701be60fc61d4079829e4b0c09d87470d42517c00d858500f20334078841522161584c2940f197820e84a2840cdb1e6510437f40798e8e1a84961813b029e006c6708167019a05b46a18079331250243378cad2702357a066d2c30276053c00d80790b0a059c3a386a10caa191c3888461019a2eac168975d2ac6557c58b80f11f7a32b2066c46100563384b278253299e489c17092f30b3e3ef406690f11959053e0b4870102764b0c388955d1aea053c0408bab056e11420b6c079282634320b4c13b0e8e1a8496196d3086e10d4abb80270e0a58f4b7a822682cf04ec00c98e2829f4464885413bac1e1d22058c0b1035a53ca08cd5852e324cda087c8f51f39034601b85be819b152c29f80cd0bed01a65ac8aa316e665640684015a36a074437c801507b201a200ac6fb0df22194954856d021e046400a83470ac632d4b348bb28233059c0b68015021e1be408c81692b06002488e4119821e1be437d81690232557c02783771a1e00242a081d4823309942918bd130c9043e0b3816d021e005437c86fb02d24aa42b68beb30ca560c756853f17a1043e00a80e90df21bec087886522f6557c0a7860b23de3ef4008871313ee0be408c410f802a21e41a3858502de043caaf813b1ab634bc04e94130e76344a09dc6e91d55043e04780b50276043c03d851915ad05be43c86f90df6517c2df8eb30ae63ecc07481672abe27dc0b6d1b103ad005637c81ff0cae05a43a481ad0df6059cb58804f25a24804aaf859f06ee17c4067801500fa06240a441698df201a41ec92d1236251b40ba8eb3030614fc8aa4063849a018a097c66d025d03fe7cb817c8093012461140f18cea079a012c0250261038e42b88b51ead) (ReplayFast.packedGroup 6 0x47740098007026200dc18d800b23ba1c4438186db0316064c01b977d124e047c2a48523284e5634bc6977f344a075a009c1390e01002e00383d901d1001e005815f24020744b58804f1646075c01980db0046004c00b8711174e02340d5801b015600bc2a98006802f004c00b40238046004e009800b02be2c8c90096b1009e00cc03182a90e221b541a880488047002c0af8b23002e1c445d38a4731a21c0a00bc00b02be04e438080e90b2a2e9c06e8eae8017004c0148017004e003401b802300121a1406e8a47001a00dc38881d12d624ab40dc81b70366064c9b58059099a002c39e85530aca058401a4027802e00a4009800d006e1c4406e8009148e558401383e101c205849688278804f041c73f8a9f021d008e0138022802f00a4009800d03a2064c01b96b1009e55849b580170d0a4ff4111804b2b1e3e72025d69f336100a6014804985c21f52014c01300920b8416d80288093004c06e8a470012003401b8049092a35cc02b404980120374009800d006e1c440258329065a0d5c024802d00b6074439e86f7313e00649c0820f03c22de426a81630251012602480128097004c06e8a470012003401b86d9094e012c1978703049e20ba025c013001a00dc06e8a470db205841ab804900b60ba416d83d68093006c02c4047b18a052a021c30f005501060fc86da805700040a1802b019d00fe3538bac807300d42b2820128a500d625680950cc500c60068a47006e01ac3888b370642148429185472c7610bc7588e5107360572017d44b08cd00b63a081388057003409c401b803604e424d401b85c2006c095813d0e8200a600681312111006e00d81d0804309f43d688fa8037003400880190e82033c6a8803a802f00243ea4013827200aa006d56100020b6c006400f85b60002006c00d03a2000400780130b76059485840138d1e006cadb8291116a184c3b2928f0e05003e00c8193000204d403e86692aa622c44358303022626c2006c1d1077a064c0008019001a006c49780350162000400784f5028e011c08883a104b60d2414d83c70186200434e9812801f0004347800f0192011c08892ab069207f2007c001001e05d4d0b850f212238b41d08121002e004a007c68f001e1c2c235802100ea004c12d866d13c20a9448784b9025a019c06a802d2ea200a2010c3a11c4a41dc1a4806f002f096c097400f824240fc038400d80320ef40c980010d1e1c4c00683a12126003c09280ed020213d42359091212e3b042dd80fb0b0e03cc0328cd5005e3ee4c44855f00c1003e03e8bd1212e42540d6859301b900360c980c901fa037c5158012801714940694007966e409a000c00103a2002c0038193007e003400b800f17422f041738e8b2442038a00bc5210b7662ac5e8869d06e1003e0e8800b000e064c006800f1846005c33a866f009a028200bc00d007e00040e88f97105a1ff41d0800b000e16ec38e88b130923a842079483056a0f32007c00d007e06ec07a4007800e003401f8193197a656457780171862003c5044017800e037c504400b807e001c006800b1b2a344a005c00103a2002c00b852117a2165401f800d027200840088879116e14acc998048804300fc006921f2549005e2908bd1007e00346328c0303762902007c46b02ee02f4bb4400b8002074403e8a4100fa010c2ca800f00fa1484005800c801f00fc006862f0c6619d43378031008251647cb88a911764a34348873280171b8401f800d0e2e1c644549161254a21e4c9989f880030744006805100960ef401f81930016014c000871d11524a3400b816b0b262f4401f800d0072285c7ed89f88003012c1de8193001a003ca028021000229aa007c00d001e5242029c0071411002e00683bd032600fc003807d01be2f440058cef197a23e4577400b8a2600fc006859302d6168c92d88b30e3a003c0054051807e012c0c9800d012e001c0678f9710ba17244a68099186252bc026c00118ad012e01f800d00962904697807d0272502401580410cde1b742ef8c6507060272025c03f001a1d8401f800d013603fa020c0071a2632d40008d668063001c0188b62807f52945428be3009a311401f83bd008222d43b2804b280a6734581404ba94a012a01fcd4917c600fc68c86f322e622ec3ae8040809b0d74026403f97c6001c00682150a4201340288a8517a22dcc3708349007e670c45a4051809a001c10a852117a2234a026c041115246b47e8404b91a62a1201fc007042a003499087191a7a19d401f4041800e08540069321297234f401fc001193100c65a880011701003e0009466800f0744003800d001e00c408b8d488063001c00686df0e3622a48d6800d06ba60fc07a400f83260034a4b88a9251a003c0258be2801f003414f8007807e529400686df000e29a462281930e36308ccab88a8800f00fc018816b03a2003436f871b116a1d94454928d077a064c003804107062f442fa8513001e2f8cce6806c801f003400792e7274a3312020c07d001a1b7c38d88a9251a064c511851725ce27e2003c00d0dbe1c6c454928d115e0ef40c98707000e3694a30837b29e616ec03482eb00822f8c68c85152c21010628b92e727da33143798bc0807f00c40b594a5001a1b7c09c871b005622a48b0803f008204e400686df0a5a013446d807d01ba0e0c17086371756))) (q (ReplayFast.packedGroup 5 0xc840748700801f003c006800b000604e400993330ab23c0436d4013800e002c09c800f001a074403e80030e020c7c969855900261b6c004865f1835004e0e88007008604c2007c00d03a201f4001800701c2631419582a100364ffc0a4400d83a201f4003831b0da6002c001813900820034aaf8558801b074403e8007001604e4369804103a201f40038313001604e41b993ab05f204c418c804f2eba557c2c091b528a63ef4004400b800e003449796b1009e002c0078033002a057c36c8160801f002c0e896b103264dac027800d000e04c4497807d0006003c00f801d00261b6400486850aca133425681b7036a036c2a2968d03f64b44a584013801a04c43888ca70012558473e400f8e2201f4009801701ba003c00440178a460372009c1310e2201f402e80090d0a004c256854501b9004e09886850caa04fc06e85250aa600e4969815280170744b58819326d6013c0068007026224bc388807d0006004c34287150016198c23984750cba017400a801728a64804969815f0655005e100820b0aa6027a00ac04f2d6200cc0af8046801755b400580a7006602943b981590e7e0312009c01300165584891401383a25ac40c9936b000e24bc388807d033607fc009804502be0c6c59b8b890e0648040eb8b970a465e3406d8031005a44ec01d4013800e1c4400681d1026200540ff8003002600b480a401383a25ac40c9936b003200340018012802b0a9c0a6401398863aec27c8e51073200fa007cb370db6039c2ab400b8e7a1d0c02c400383a2003c03e80030e6204e400581ab0116013cb1480151666089a007c07d00061cc409c8007001607e437e96ab2d6216040078baa8007001c00b80030042004c2dd81a703565ac408c4013802600860e880070016005c09c802700fa01fc0148397004656dc454928d11621f2c0cd855d02d606145e881870706059428985ab004205047d485a703b200f4077889d08de11b4c1b4029800e005c09c802706e60d1cc5895b6804f074401380c702d601f41b9834707961ff48c19839016e0db40b2911c804f031c1cc81d1016e01f40b28004802f001c00b8027027200a405b815706da4ab48904029802e009c06380bf02d660e43fa925b2d1201fa013c017002600340b581930032009c0e28105022a35f406b402782460e6cc1e92fb30a9005e33480170e3a22c445a886b0eca009c00680130326200c4a399a11725009e334871d116a1d94454928d02d601fcb43880317b5008e03e800b0116013c09c86690e3a22d43b295832ac20f2c1a38b331fe1005e05d81d0802700340c5400b800e47740058017001a004a00bc00b000e) (q (ReplayFast.packedGroup 2 0x340058139001e001437f870108c214fcbae400f8db2003c37f870118ee1564041832a801f0c84c628558800b003400581d1000e148406e81390009003600681d100fa003c36d865f17a2002c0038013001204e4b588025002a0dcc2b681328027003436d800b02723aba007c1d100fa001c0058139001e) (ReplayFast.packedGroup 1 0x15800103a20014006800b00fa000c0038139001e00240098321318a4b4478480dd28da16fc2a28593002211c434294428027001c00181d100fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40204 : (runProg 6 (evenMask 217) (s40204,get4 s40204 0) p40204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h47 h64 h78 h80 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7364,(R u1 Z8 1)⟩,⟨Z895,(R (R Z4860 u78 78) u109 109),Z895,Z895⟩,⟨Z1750,(R (R Z5504 u91 91) u120 120),Z1750,Z1750⟩,⟨Z2639,Z6401,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z192 1),Z3803,(R Z7645 u30 30),(R u1 Z192 1)⟩,⟨Z1099,(R Z5025 u120 120),Z1099,Z1099⟩,⟨Z1937,Z5667,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6610,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4305,(R (R Z7768 u30 30) u64 64),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5167 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z5769 u112 112),Z2053,Z2053⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z6877 u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z621,(R Z4758 u78 78),Z621,Z621⟩,⟨Z1499,(R Z5404 u120 120),Z1499,Z1499⟩,⟨(R Z2240 u123 123),(R Z5989 u30 30),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3384,(R Z7127 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7502 u30 30),(R u65 Z30 65)⟩,⟨Z947,(R (R Z4878 u78 78) u109 109),Z947,Z947⟩,⟨Z1796,Z5537,Z1796,Z1796⟩,⟨(R Z2692 u60 60),(R Z6455 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z251,Z3854,(R Z7669 u46 46),Z251⟩,⟨Z1119,Z5083,Z1119,Z1119⟩,⟨Z1967,(R Z5688 u112 112),Z1967,Z1967⟩,⟨(R u117 Z2846 117),(R Z6670 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4493,(R (R Z7795 u47 47) u64 64),(R Z487 u78 78)⟩,⟨Z1326,(R Z5316 u91 91),Z1326,Z1326⟩,⟨(R u121 Z2112 121),(R Z5800 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3198,Z6923,Z3198,Z3198⟩⟩,⟨⟨Z719,(R (R Z4792 u78 78) u112 112),Z719,Z719⟩,⟨(R u32 (R u23 Z1558 23) 32),(R (R Z5427 u91 91) u120 120),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6062 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3441,(R Z7163 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R Z7568 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4900 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R (R Z5559 u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2734 53),Z6497,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3885,(R Z7695 u30 30),(R Z328 u87 87)⟩,⟨(R u23 Z1146 23),(R Z5108 u112 112),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z2003 u47 47),Z5719,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R Z6738 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z541,(R Z4668 u112 112),(R Z7832 u64 64),Z541⟩,⟨Z1363,Z5335,Z1363,Z1363⟩,⟨Z2164,(R Z5827 u109 109),Z2164,Z2164⟩,⟨Z3247,(R (R Z6997 u30 30) u46 46),Z3247,Z3247⟩⟩,⟨⟨Z746,(R (R Z4811 u78 78) u91 91),Z746,Z746⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5460 u91 91) u120 120),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6146,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3500,Z7242,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R Z7602 u47 47),(R u68 Z163 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4964 u91 91),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u68 Z1864 68),Z5580,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4016 u78 78),(R (R Z7740 u30 30) u64 64),(R u80 (R u68 Z371 68) 80)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5144 u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2023,(R Z5743 u120 120),Z2023,Z2023⟩,⟨(R u57 Z2953 57),(R Z6838 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4739 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),(R Z5375 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2210 u47 47),Z5855,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3335,(R Z7052 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4842 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5483 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6266,Z2576,Z2576⟩,⟨Z3572,(R Z7319 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3625,(R Z7373 u46 46),(R u1 Z14 1)⟩,⟨Z903,(R (R Z4864 u78 78) u120 120),Z903,Z903⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨Z2658,(R Z6412 u30 30),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R (R Z7649 u30 30) u47 47),(R u65 Z208 65)⟩,⟨Z1103,(R Z5036 u112 112),Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R Z5672 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6626 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R Z4349 u91 91),(R Z7779 u47 47),Z436⟩,⟨(R Z1309 u30 30),(R Z5172 u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2078 u112 112),(R Z5775 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6882 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4762 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1544,Z5411,Z1544,Z1544⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3412,(R (R Z7133 u30 30) u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R Z7525 u30 30),(R u65 Z34 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4883 u78 78) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1803,(R Z5543 u109 109),Z1803,Z1803⟩,⟨(R u124 Z2706 124),Z6462,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z7675 u47 47),(R Z275 u78 78)⟩,⟨Z1123,(R Z5088 u91 91),Z1123,Z1123⟩,⟨Z1971,Z5696,Z1971,Z1971⟩,⟨Z2871,(R (R Z6690 u46 46) u47 47),Z2871,Z2871⟩⟩,⟨⟨(R Z492 u78 78),Z4569,Z7806,(R Z492 u78 78)⟩,⟨(R Z1337 u122 122),(R (R Z5320 u91 91) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2125 121),(R Z5807 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3205 u122 122),(R Z6961 u30 30),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u80 Z733 80),(R Z4797 u78 78),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5444 u91 91),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2391,Z6078,Z2391,Z2391⟩,⟨Z3452,(R (R Z7169 u46 46) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,Z7576,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4915,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R Z5565 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z6533 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u87 87),(R Z3975 u78 78),(R Z7708 u46 46),(R Z333 u87 87)⟩,⟨(R u23 Z1153 23),Z5113,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2008,Z5724,Z2008,Z2008⟩,⟨(R u57 Z2927 57),(R Z6775 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4694 u120 120),(R (R Z7839 u46 46) u64 64),Z546⟩,⟨(R u32 Z1395 32),Z5353,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2171,(R (R Z5834 u109 109) u120 120),Z2171,Z2171⟩,⟨(R Z3260 u123 123),Z7004,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z751,(R Z4816 u78 78),Z751,Z751⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5466 u91 91) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z6170,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3530,(R (R Z7256 u30 30) u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R Z7622 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z4975 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z5653,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z6562 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4032 u78 78),(R (R Z7753 u30 30) u64 64),(R u80 (R u68 Z378 68) 80)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5150 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2027,Z5752,Z2027,Z2027⟩,⟨(R u57 Z3010 57),(R (R Z6845 u30 30) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4743 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R Z5383 u112 112),Z1473,Z1473⟩,⟨Z2216,(R Z5864 u120 120),Z2216,Z2216⟩,⟨Z3351,Z7087,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z4847 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5488 u91 91) u112 112),Z1712,Z1712⟩,⟨Z2585,(R Z6282 u47 47),Z2585,Z2585⟩,⟨Z3579,(R Z7333 u30 30),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨Z914,(R (R Z4869 u78 78) u112 112),Z914,Z914⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R Z2665 u123 123),Z6426,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z225,Z3831,Z7654,Z225⟩,⟨Z1108,(R Z5041 u112 112),Z1108,Z1108⟩,⟨Z1957,Z5678,Z1957,Z1957⟩,⟨(R u53 Z2817 53),(R Z6642 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z453,(R Z4368 u91 91),(R Z7784 u47 47),Z453⟩,⟨(R Z1313 u30 30),(R Z5179 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5784 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6892,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,(R Z4767 u78 78),Z657,Z657⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5419 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2266 u60 60),(R Z6026 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3418,Z7139,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4888 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R Z5547 u120 120),Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z6474,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R (R Z7682 u46 46) u47 47),(R Z280 u78 78)⟩,⟨Z1127,(R (R Z5095 u91 91) u112 112),Z1127,Z1127⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨Z2882,(R Z6702 u47 47),Z2882,Z2882⟩⟩,⟨⟨Z512,(R Z4629 u109 109),(R (R Z7814 u46 46) u64 64),Z512⟩,⟨Z1344,(R Z5325 u91 91),Z1344,Z1344⟩,⟨Z2151,Z5816,Z2151,Z2151⟩,⟨Z3211,Z6973,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z737 80),(R (R Z4802 u78 78) u91 91),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1566,(R Z5449 u91 91),Z1566,Z1566⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6098 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3458,(R Z7187 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R Z7587 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4952 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z5570 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R Z6538 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3992 u78 78) u91 91),(R (R Z7731 u47 47) u64 64),(R u4 Z341 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5130 u109 109),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2012,(R Z5730 u109 109),Z2012,Z2012⟩,⟨(R u121 Z2940 121),Z6809,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4708,(R (R Z7847 u47 47) u64 64),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R Z5359 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2180,(R Z5842 u112 112),Z2180,Z2180⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7021 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R Z4820 u78 78),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5473 u91 91) u109 109),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6202,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,(R Z7264 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3784,(R Z7630 u47 47),(R u68 Z173 68)⟩,⟨(R Z1070 u87 87),(R Z4995 u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1900 117),Z5657,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),Z6570,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4047 u78 78),(R (R Z7759 u30 30) u46 46),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5156,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2032,Z5760,Z2032,Z2032⟩,⟨(R u57 Z3014 57),(R Z6853 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z605,(R (R Z4747 u78 78) u120 120),Z605,Z605⟩,⟨Z1479,(R (R Z5390 u109 109) u112 112),Z1479,Z1479⟩,⟨Z2222,(R Z5914 u30 30),Z2222,Z2222⟩,⟨Z3357,(R Z7106 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z877,(R (R Z4851 u78 78) u109 109),Z877,Z877⟩,⟨Z1734,(R (R Z5493 u91 91) u112 112),Z1734,Z1734⟩,⟨(R Z2607 u122 122),(R Z6361 u30 30),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3593,(R Z7343 u30 30),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7394 u46 46) u64 64),(R u65 Z25 65)⟩,⟨Z926,(R Z4874 u78 78),Z926,Z926⟩,⟨Z1788,Z5532,Z1788,Z1788⟩,⟨Z2672,Z6449,Z2672,Z2672⟩⟩,⟨⟨Z243,Z3837,Z7658,Z243⟩,⟨Z1115,Z5077,Z1115,Z1115⟩,⟨Z1963,(R (R Z5683 u109 109) u120 120),Z1963,Z1963⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6658 u46 46),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z464,(R Z4396 u112 112),(R Z7790 u64 64),Z464⟩,⟨Z1319,Z5185,Z1319,Z1319⟩,⟨(R u57 Z2095 57),(R (R Z5792 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6910,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4788 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1554 32),(R (R Z5423 u91 91) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u124 Z2278 124),Z6050,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3425,(R Z7148 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R Z7556 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4894 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z6490 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u23 Z301 23),Z3881,(R Z7688 u30 30),(R u23 Z301 23)⟩,⟨(R u23 Z1135 23),(R Z5101 u91 91),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1981,(R Z5709 u109 109),Z1981,Z1981⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z523,(R Z4647 u109 109),(R Z7826 u64 64),Z523⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨(R Z2159 u46 46),(R (R Z5821 u109 109) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6980,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z741 80),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u80 Z741 80),(R u80 Z741 80)⟩,⟨Z1572,(R (R Z5456 u91 91) u109 109),Z1572,Z1572⟩,⟨Z2445,Z6122,Z2445,Z2445⟩,⟨Z3491,Z7229,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R (R Z7596 u30 30) u64 64),(R u4 Z158 4)⟩,⟨Z1023,(R (R Z4958 u91 91) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z6546 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4007 u78 78),(R Z7736 u30 30),(R u68 Z361 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5137,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2018,(R (R Z5734 u112 112) u120 120),Z2018,Z2018⟩,⟨(R u121 Z2944 121),(R Z6825 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4733 u78 78),(R (R Z7852 u47 47) u64 64),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u124 Z1436 124),(R Z5369 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2187 u122 122),(R (R Z5848 u112 112) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3323,(R (R Z7031 u46 46) u47 47),Z3323,Z3323⟩⟩,⟨⟨Z811,(R Z4838 u78 78),Z811,Z811⟩,⟨Z1680,(R (R Z5477 u91 91) u120 120),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6242,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R (R Z7291 u47 47) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3792,(R Z7639 u46 46),(R u1 Z180 1)⟩,⟨Z1088,(R Z5014 u112 112),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z5662,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R Z6588 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4101,(R (R Z7764 u30 30) u46 46),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5161 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R (R Z5764 u109 109) u120 120),Z2044,Z2044⟩,⟨(R u124 Z3097 124),(R Z6868 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z615,(R (R Z4753 u78 78) u91 91),Z615,Z615⟩,⟨Z1495,(R Z5397 u112 112),Z1495,Z1495⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨Z3375,(R Z7114 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z887,(R (R Z4855 u78 78) u120 120),Z887,Z887⟩,⟨Z1743,(R Z5498 u91 91),Z1743,Z1743⟩,⟨Z2613,(R Z6386 u46 46),Z2613,Z2613⟩,⟨Z3613,(R Z7356 u30 30),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R Z7366 u46 46),(R u1 Z11 1)⟩,⟨Z897,(R (R Z4861 u78 78) u112 112),Z897,Z897⟩,⟨Z1755,(R (R Z5505 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7646 u30 30),(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),(R (R Z5029 u109 109) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5668 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),(R Z6614 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4307,Z7770,(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R (R Z5168 u109 109) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2057,(R (R Z5770 u112 112) u120 120),Z2057,Z2057⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z6878 u46 46) u47 47),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z624,(R Z4759 u78 78),Z624,Z624⟩,⟨Z1531,Z5407,Z1531,Z1531⟩,⟨(R Z2241 u123 123),(R Z5990 u30 30),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3385,(R Z7128 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z7503,(R u65 Z31 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z4879 u78 78) u109 109) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1797,(R Z5538 u120 120),Z1797,Z1797⟩,⟨(R u124 Z2694 124),(R Z6456 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z258,Z3861,(R Z7670 u47 47),Z258⟩,⟨Z1120,(R Z5084 u120 120),Z1120,Z1120⟩,⟨Z1968,(R (R Z5689 u112 112) u120 120),Z1968,Z1968⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z6674 u46 46),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4520,(R Z7796 u64 64),(R Z488 u78 78)⟩,⟨Z1328,(R Z5317 u91 91),Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R Z5801 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3199,(R Z6928 u46 46),Z3199,Z3199⟩⟩,⟨⟨Z722,(R Z4793 u78 78),Z722,Z722⟩,⟨(R u32 Z1559 32),(R Z5429 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6066,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3443,(R Z7166 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,Z7569,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4903 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5561 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6498,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,Z3886,(R (R Z7696 u30 30) u64 64),Z329⟩,⟨(R u23 Z1150 23),Z5109,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2004,Z5720,Z2004,Z2004⟩,⟨(R u57 Z2921 57),(R Z6747 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4672 u112 112),Z7835,(R Z543 u91 91)⟩,⟨Z1364,(R Z5336 u120 120),Z1364,Z1364⟩,⟨Z2166,(R (R Z5828 u109 109) u120 120),Z2166,Z2166⟩,⟨Z3257,(R (R Z6998 u30 30) u47 47),Z3257,Z3257⟩⟩,⟨⟨Z747,(R (R Z4812 u78 78) u91 91),Z747,Z747⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5462 u91 91),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6154 u46 46),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3505,(R Z7247 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R Z7604 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R Z4965 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,(R Z5582 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R (R Z6557 u30 30) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4024 u78 78) u112 112),(R Z7743 u30 30),(R u68 Z372 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5146,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2024,Z5745,Z2024,Z2024⟩,⟨(R u57 Z2954 57),(R Z6839 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4740 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),(R Z5378 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2212 u47 47),Z5856,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,(R Z7064 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6270,Z2581,Z2581⟩,⟨Z3574,Z7323,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7376 u64 64),(R u1 Z15 1)⟩,⟨Z908,(R Z4866 u78 78),Z908,Z908⟩,⟨Z1763,Z5523,Z1763,Z1763⟩,⟨(R Z2660 u123 123),Z6414,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R Z7650 u30 30),(R u65 Z212 65)⟩,⟨Z1104,(R Z5037 u112 112),Z1104,Z1104⟩,⟨Z1952,(R Z5673 u112 112),Z1952,Z1952⟩,⟨(R u53 Z2808 53),Z6630,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R (R Z4356 u91 91) u120 120),(R Z7781 u64 64),Z440⟩,⟨(R Z1310 u30 30),(R (R Z5174 u112 112) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2079 u120 120),Z5778,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4763 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5413 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2249,Z6010,Z2249,Z2249⟩,⟨Z3413,(R (R Z7134 u30 30) u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R (R Z7527 u30 30) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4884 u78 78) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1805,(R Z5544 u112 112),Z1805,Z1805⟩,⟨(R u124 Z2707 124),Z6466,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z7677 u64 64),(R Z276 u78 78)⟩,⟨Z1124,(R Z5090 u91 91),Z1124,Z1124⟩,⟨Z1972,Z5697,Z1972,Z1972⟩,⟨Z2878,(R Z6694 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z493,Z4585,Z7810,Z493⟩,⟨(R Z1338 u122 122),(R Z5321 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2131 u109 109),Z5809,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3206 u122 122),(R Z6967 u46 46),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u80 Z734 80),(R Z4798 u78 78),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R u32 Z1563 32),(R Z5445 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6086 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3454,(R (R Z7171 u47 47) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R Z7577 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4920,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R Z5566 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R Z6534 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,(R Z3977 u78 78),(R Z7719 u46 46),Z334⟩,⟨(R u23 Z1154 23),Z5114,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2009,(R (R Z5725 u109 109) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R Z6778 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4701,(R (R Z7841 u47 47) u64 64),(R u4 Z548 4)⟩,⟨Z1396,Z5354,Z1396,Z1396⟩,⟨Z2173,(R Z5837 u109 109),Z2173,Z2173⟩,⟨Z3261,(R Z7005 u46 46),Z3261,Z3261⟩⟩,⟨⟨Z757,(R Z4817 u78 78),Z757,Z757⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5469 u91 91) u120 120),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6186,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7259,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R Z7626 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z4978,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z5654,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4033 u78 78) u120 120),(R (R Z7755 u30 30) u46 46),(R u68 Z379 68)⟩,⟨Z1235,Z5151,Z1235,Z1235⟩,⟨Z2028,(R Z5754 u112 112),Z2028,Z2028⟩,⟨(R u57 Z3011 57),(R (R Z6847 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,(R (R Z4744 u78 78) u112 112),Z599,Z599⟩,⟨Z1474,(R Z5386 u120 120),Z1474,Z1474⟩,⟨Z2217,(R Z5865 u120 120),Z2217,Z2217⟩,⟨Z3352,(R Z7091 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z859,(R Z4848 u78 78),Z859,Z859⟩,⟨Z1718,(R (R Z5489 u91 91) u112 112),Z1718,Z1718⟩,⟨Z2598,(R Z6284 u47 47),Z2598,Z2598⟩,⟨Z3586,Z7334,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7388 u46 46),(R u65 Z20 65)⟩,⟨Z915,(R Z4870 u78 78),Z915,Z915⟩,⟨Z1773,(R Z5528 u120 120),Z1773,Z1773⟩,⟨Z2666,(R Z6434 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3832,Z7655,Z228⟩,⟨Z1110,(R Z5052 u120 120),Z1110,Z1110⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,Z4377,Z7785,Z459⟩,⟨Z1315,Z5181,Z1315,Z1315⟩,⟨Z2083,(R Z5785 u120 120),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4784 u78 78) u91 91),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1551 u78 78),(R Z5420 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2267 u60 60),Z6030,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3420,(R Z7141 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7533,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4890 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z6478 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3878,(R (R Z7684 u46 46) u64 64),Z281⟩,⟨Z1128,(R Z5096 u91 91),Z1128,Z1128⟩,⟨Z1976,(R Z5703 u120 120),Z1976,Z1976⟩,⟨(R Z2883 u64 64),(R (R Z6708 u47 47) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4633 u109 109) u120 120),Z7821,Z514⟩,⟨Z1346,(R Z5326 u91 91),Z1346,Z1346⟩,⟨Z2152,(R (R Z5817 u109 109) u112 112),Z2152,Z2152⟩,⟨(R (R Z3232 u47 47) u64 64),Z6976,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z738 80),(R (R Z4803 u78 78) u91 91),(R u80 Z738 80),(R u80 Z738 80)⟩,⟨(R u23 Z1568 23),(R (R Z5450 u91 91) u120 120),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6100 u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3467,Z7221,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R Z7588 u30 30),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z4954 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z5571 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R Z6540 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3996 u78 78),(R Z7733 u30 30),(R u4 Z346 4)⟩,⟨(R u23 Z1186 23),(R Z5131 u112 112),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2013,(R Z5731 u109 109),Z2013,Z2013⟩,⟨(R u121 Z2941 121),Z6818,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4713 u120 120),(R (R Z7849 u46 46) u47 47),(R u4 Z561 4)⟩,⟨(R u32 Z1406 32),Z5361,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2183 u122 122),(R (R Z5843 u112 112) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3317,(R Z7023 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R Z4822 u78 78) u120 120),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨Z1659,(R (R Z5474 u91 91) u112 112),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6210,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3539,(R Z7274 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3786,(R (R Z7631 u47 47) u64 64),(R u68 Z174 68)⟩,⟨Z1076,Z5001,Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z5658,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6574,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4048 u78 78),(R (R Z7760 u30 30) u47 47),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5157 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R (R Z5761 u109 109) u112 112),Z2033,Z2033⟩,⟨(R u57 Z3015 57),(R Z6855 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z606,(R Z4749 u78 78),Z606,Z606⟩,⟨Z1481,(R (R Z5393 u109 109) u120 120),Z1481,Z1481⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨Z3359,Z7107,Z3359,Z3359⟩⟩,⟨⟨Z879,(R (R Z4852 u78 78) u112 112),Z879,Z879⟩,⟨Z1735,(R Z5494 u91 91),Z1735,Z1735⟩,⟨(R Z2608 u122 122),(R Z6362 u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3594,(R Z7349 u46 46),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7396 u47 47) u64 64),(R u65 Z26 65)⟩,⟨(R u23 Z928 23),(R Z4875 u78 78),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨Z2673,Z6450,Z2673,Z2673⟩⟩,⟨⟨Z248,Z3839,(R Z7659 u64 64),Z248⟩,⟨Z1116,Z5079,Z1116,Z1116⟩,⟨Z1964,(R Z5685 u109 109),Z1964,Z1964⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6661 u47 47),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z466,(R Z4405 u120 120),(R (R Z7791 u46 46) u47 47),Z466⟩,⟨Z1320,Z5186,Z1320,Z1320⟩,⟨(R u57 Z2097 57),(R Z5795 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6916 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z705,(R Z4789 u78 78),Z705,Z705⟩,⟨(R u32 (R u23 Z1555 23) 32),(R (R Z5424 u91 91) u112 112),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u124 Z2282 124),Z6054,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3427,(R Z7157 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3707,(R Z7560 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4896 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R Z5555 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6493 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z3882,(R Z7691 u30 30),Z303⟩,⟨(R u23 Z1137 23),Z5103,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1984,(R Z5710 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z6722,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z526,(R Z4653 u112 112),(R (R Z7827 u46 46) u47 47),Z526⟩,⟨Z1352,Z5331,Z1352,Z1352⟩,⟨(R Z2161 u46 46),(R (R Z5822 u109 109) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3237 u47 47),(R Z6981 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z743,(R (R Z4807 u78 78) u91 91),Z743,Z743⟩,⟨(R u23 Z1573 23),(R (R Z5457 u91 91) u112 112),(R u23 Z1573 23),(R u23 Z1573 23)⟩,⟨Z2446,(R Z6129 u30 30),Z2446,Z2446⟩,⟨Z3493,Z7233,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,Z7599,(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z4959 u91 91) u112 112),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R Z6549 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4008 u78 78),(R (R Z7737 u30 30) u46 46),(R u80 (R u68 Z365 68) 80)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5140 u109 109),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2020,(R Z5736 u112 112),Z2020,Z2020⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6828 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4735 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5371,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2188 u122 122),(R (R Z5849 u112 112) u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3325,(R (R Z7033 u46 46) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R Z4839 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5480 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6250,Z2560,Z2560⟩,⟨Z3568,(R Z7292 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3793,(R Z7642 u64 64),(R u1 Z181 1)⟩,⟨Z1095,(R Z5017 u120 120),Z1095,Z1095⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R Z6590 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4149,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5164,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,(R Z5766 u109 109),Z2047,Z2047⟩,⟨(R u124 Z3098 124),(R Z6870 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z618,(R Z4754 u78 78),Z618,Z618⟩,⟨Z1496,(R (R Z5399 u112 112) u120 120),Z1496,Z1496⟩,⟨(R Z2236 u123 123),Z5978,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3376,(R Z7117 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z888,(R Z4857 u78 78),Z888,Z888⟩,⟨Z1744,(R (R Z5499 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2623,(R Z6390 u47 47),Z2623,Z2623⟩,⟨Z3614,(R (R Z7358 u30 30) u46 46),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7367 u47 47),(R u1 Z12 1)⟩,⟨Z899,(R Z4862 u78 78),Z899,Z899⟩,⟨Z1760,(R Z5508 u91 91),Z1760,Z1760⟩,⟨Z2646,(R Z6409 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7647 u30 30),(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),(R (R Z5032 u109 109) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1947,Z5670,Z1947,Z1947⟩,⟨(R u117 Z2789 117),(R Z6618 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4345 u91 91),(R Z7772 u46 46),(R u65 Z430 65)⟩,⟨Z1288,(R Z5170 u109 109),Z1288,Z1288⟩,⟨Z2060,(R Z5772 u112 112),Z2060,Z2060⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z6879 u46 46),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z637,(R (R Z4760 u78 78) u109 109),Z637,Z637⟩,⟨Z1533,(R Z5408 u120 120),Z1533,Z1533⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨Z3386,(R Z7129 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7508 u46 46),(R u65 Z32 65)⟩,⟨(R Z966 u87 87),(R (R Z4881 u78 78) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1799,Z5540,Z1799,Z1799⟩,⟨(R u124 Z2700 124),Z6457,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z264,Z3866,(R Z7672 u64 64),Z264⟩,⟨Z1121,Z5086,Z1121,Z1121⟩,⟨Z1969,(R Z5691 u112 112),Z1969,Z1969⟩,⟨Z2865,(R Z6678 u47 47),Z2865,Z2865⟩⟩,⟨⟨Z490,Z4533,(R Z7799 u46 46),Z490⟩,⟨Z1331,(R Z5318 u91 91),Z1331,Z1331⟩,⟨(R u121 Z2119 121),(R Z5803 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3200,(R Z6931 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4794 u78 78),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 Z1560 32),(R Z5430 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6070,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3446,(R (R Z7167 u46 46) u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,Z7572,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4906 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6502,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3954,Z7699,(R Z330 u87 87)⟩,⟨(R u23 Z1151 23),Z5110,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2005,(R Z5721 u120 120),Z2005,Z2005⟩,⟨(R u57 Z2922 57),(R Z6763 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4673,(R Z7836 u64 64),(R Z544 u91 91)⟩,⟨Z1367,Z5339,Z1367,Z1367⟩,⟨Z2167,(R Z5830 u109 109),Z2167,Z2167⟩,⟨(R Z3258 u123 123),(R Z6999 u30 30),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z748,(R Z4814 u78 78),Z748,Z748⟩,⟨(R u32 Z1611 32),(R Z5463 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6158 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3527,(R Z7248 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R Z7617 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),Z4968,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z5583 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R (R Z6560 u30 30) u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),(R Z4025 u78 78),(R (R Z7744 u30 30) u46 46),(R u68 Z373 68)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5147,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2025,(R Z5748 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2955 57),(R Z6842 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4741 u78 78),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R Z1471 u30 30),Z5381,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2214 u47 47),(R Z5858 u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3339,(R Z7067 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R Z4844 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5486 u91 91) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6274,Z2582,Z2582⟩,⟨Z3575,(R Z7328 u46 46),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R Z7382 u64 64),(R u1 Z16 1)⟩,⟨Z911,(R Z4867 u78 78),Z911,Z911⟩,⟨Z1764,(R Z5525 u112 112),Z1764,Z1764⟩,⟨(R Z2661 u123 123),Z6418,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3829,(R (R Z7651 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1105,(R (R Z5038 u112 112) u120 120),Z1105,Z1105⟩,⟨Z1954,Z5675,Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6634,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z446,(R Z4364 u91 91),Z7782,Z446⟩,⟨(R Z1311 u30 30),(R Z5176 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5779 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6888,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4764 u78 78) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1548 u96 96),(R Z5414 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2255,(R Z6014 u46 46),Z2255,Z2255⟩,⟨Z3415,(R Z7135 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R (R Z7528 u30 30) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R (R Z4885 u78 78) u112 112) u120 120),Z970,Z970⟩,⟨Z1808,Z5545,Z1808,Z1808⟩,⟨(R Z2715 u120 120),Z6469,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z277,Z3875,(R Z7679 u47 47),Z277⟩,⟨Z1125,(R Z5091 u91 91),Z1125,Z1125⟩,⟨Z1973,(R Z5698 u120 120),Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R (R Z6698 u46 46) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z503,Z4587,(R Z7811 u64 64),Z503⟩,⟨(R Z1339 u122 122),(R Z5322 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2136,(R Z5812 u120 120),Z2136,Z2136⟩,⟨(R Z3207 u122 122),(R Z6970 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u80 Z735 80),(R (R Z4799 u78 78) u91 91),(R u80 Z735 80),(R u80 Z735 80)⟩,⟨(R u23 Z1564 23),(R (R Z5447 u91 91) u112 112),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6090 u47 47),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3455,(R Z7172 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3733,(R Z7578 u30 30),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R Z4945 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5567 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z6536 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3985 u78 78),(R (R Z7727 u46 46) u47 47),(R u4 Z335 4)⟩,⟨(R u23 Z1155 23),Z5128,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2010,(R Z5727 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z6796 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4705,(R Z7842 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1399 32),(R Z5355 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2175,(R (R Z5839 u112 112) u120 120),Z2175,Z2175⟩,⟨(R Z3263 u123 123),(R Z7006 u47 47),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z4818 u78 78) u109 109),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5471 u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6193 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7261 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R (R Z7627 u46 46) u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4992,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R Z5655 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,(R (R Z4035 u78 78) u120 120),(R (R Z7756 u30 30) u47 47),Z387⟩,⟨(R u57 Z1239 57),Z5152,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2029,Z5755,Z2029,Z2029⟩,⟨(R u57 Z3012 57),Z6850,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z602,(R Z4745 u78 78),Z602,Z602⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3353,(R Z7094 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4849 u78 78),Z864,Z864⟩,⟨Z1724,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1724,Z1724⟩,⟨Z2599,Z6286,Z2599,Z2599⟩,⟨Z3589,(R Z7339 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7392 u46 46) u47 47),(R u65 Z21 65)⟩,⟨Z916,(R Z4871 u78 78),Z916,Z916⟩,⟨Z1782,Z5530,Z1782,Z1782⟩,⟨Z2667,(R Z6438 u47 47),Z2667,Z2667⟩⟩,⟨⟨Z237,Z3833,(R Z7656 u46 46),Z237⟩,⟨Z1113,(R Z5053 u120 120),Z1113,Z1113⟩,⟨Z1961,(R (R Z5680 u109 109) u112 112),Z1961,Z1961⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6650 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z461,(R Z4393 u112 112),(R Z7786 u64 64),Z461⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z5788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3158,(R Z6900 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4785 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5421 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u124 Z2271 124),Z6034,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3422,(R Z7142 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7535 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z4892 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R Z5552 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z6482 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u23 Z289 23),Z3879,(R Z7685 u47 47),(R u23 Z289 23)⟩,⟨(R u23 Z1132 23),(R (R Z5098 u91 91) u120 120),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1977,(R Z5704 u120 120),Z1977,Z1977⟩,⟨(R Z2884 u64 64),(R Z6710 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z515,(R (R Z4635 u109 109) u120 120),(R Z7822 u64 64),Z515⟩,⟨Z1347,Z5328,Z1347,Z1347⟩,⟨(R Z2157 u46 46),(R (R Z5818 u109 109) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3233 u64 64),Z6977,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z739 80),(R (R Z4804 u78 78) u91 91),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1569,(R Z5452 u91 91),Z1569,Z1569⟩,⟨(R (R Z2400 u78 78) u112 112),Z6118,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3488,(R Z7226 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,(R (R Z7593 u30 30) u46 46),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4956 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z5572,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z6541 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4004 u78 78),(R Z7734 u30 30),(R u4 Z347 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5132,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2014,(R Z5732 u112 112),Z2014,Z2014⟩,⟨(R u121 Z2942 121),(R Z6819 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4715 u120 120),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u4 Z566 4)⟩,⟨(R Z1418 u60 60),Z5362,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2185 u122 122),(R Z5845 u112 112),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3319,(R Z7026 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R Z4824 u78 78),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),(R Z5475 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6218 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R Z7282 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3787,(R Z7633 u30 30),Z175⟩,⟨Z1077,(R Z5005 u112 112),Z1077,Z1077⟩,⟨(R u117 Z1907 117),(R Z5659 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),Z6581,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4061 u91 91),(R (R Z7762 u30 30) u64 64),(R u1 Z404 1)⟩,⟨(R u57 Z1250 57),(R Z5158 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2038,(R Z5762 u109 109),Z2038,Z2038⟩,⟨(R u124 Z3095 124),(R Z6859 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z608,(R Z4750 u78 78),Z608,Z608⟩,⟨Z1485,(R Z5395 u109 109),Z1485,Z1485⟩,⟨Z2226,Z5958,Z2226,Z2226⟩,⟨Z3372,(R Z7108 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z882,(R Z4853 u78 78),Z882,Z882⟩,⟨Z1736,(R (R Z5495 u91 91) u120 120),Z1736,Z1736⟩,⟨(R Z2610 u122 122),Z6370,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R Z7352 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7397 u64 64),(R u65 Z28 65)⟩,⟨(R u23 Z935 23),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1790,(R Z5534 u109 109),Z1790,Z1790⟩,⟨Z2679,(R Z6453 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z249,Z3840,Z7662,Z249⟩,⟨Z1117,(R Z5080 u109 109),Z1117,Z1117⟩,⟨Z1965,(R Z5686 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z6662 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z476,(R Z4407 u120 120),(R (R Z7793 u46 46) u64 64),Z476⟩,⟨Z1322,(R Z5188 u120 120),Z1322,Z1322⟩,⟨(R u57 Z2100 57),(R Z5797 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6919,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z716,(R Z4790 u78 78),Z716,Z716⟩,⟨(R u32 Z1556 32),(R Z5425 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u124 Z2284 124),Z6058,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3428,(R Z7159 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,(R Z7562 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4897 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5557,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z6494 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z316,Z3883,(R Z7692 u30 30),Z316⟩,⟨(R u23 Z1141 23),Z5104,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R Z1998 u47 47),(R Z5713 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R Z6727 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z532,(R (R Z4657 u112 112) u120 120),(R (R Z7829 u46 46) u64 64),Z532⟩,⟨Z1355,(R Z5332 u109 109),Z1355,Z1355⟩,⟨(R Z2162 u46 46),(R (R Z5824 u109 109) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3245,(R Z6982 u30 30),Z3245,Z3245⟩⟩,⟨⟨Z744,(R (R Z4808 u78 78) u91 91),Z744,Z744⟩,⟨Z1595,(R Z5458 u91 91),Z1595,Z1595⟩,⟨Z2447,Z6138,Z2447,Z2447⟩,⟨Z3495,(R Z7237 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,Z7600,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z4960 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z5577 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6552 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4009 u78 78),(R (R Z7738 u30 30) u47 47),(R u68 Z366 68)⟩,⟨(R u32 Z1197 32),(R Z5141 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2021,(R Z5737 u112 112),Z2021,Z2021⟩,⟨(R u57 Z2951 57),(R Z6829 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4736 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2189,(R Z5852 u112 112),Z2189,Z2189⟩,⟨Z3331,(R (R Z7035 u47 47) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z817 1),(R Z4840 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,(R Z6253 u30 30),Z2573,Z2573⟩,⟨Z3569,(R Z7310 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3799,(R Z7643 u30 30),(R u1 Z182 1)⟩,⟨(R Z1097 u30 30),Z5020,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R Z5664 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2785 117),Z6602,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4169,(R (R Z7766 u30 30) u47 47),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5165 u109 109) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2050,(R Z5767 u109 109),Z2050,Z2050⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z6873 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z619,(R Z4756 u78 78),Z619,Z619⟩,⟨Z1497,(R Z5401 u112 112),Z1497,Z1497⟩,⟨(R Z2238 u123 123),Z5982,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3380,(R Z7118 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z889,(R Z4858 u78 78),Z889,Z889⟩,⟨Z1746,(R Z5501 u91 91),Z1746,Z1746⟩,⟨Z2634,Z6394,Z2634,Z2634⟩,⟨Z3615,(R (R Z7359 u30 30) u47 47),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7369 u64 64),(R u1 Z13 1)⟩,⟨Z901,(R Z4863 u78 78),Z901,Z901⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨Z2649,(R Z6410 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R (R Z7648 u30 30) u46 46),(R u65 Z207 65)⟩,⟨(R Z1102 u30 30),(R Z5035 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),Z5671,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4347 u91 91),(R Z7778 u46 46),(R u65 Z431 65)⟩,⟨Z1302,(R Z5171 u109 109),Z1302,Z1302⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5773 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z639,(R (R Z4761 u78 78) u112 112),Z639,Z639⟩,⟨Z1535,Z5410,Z1535,Z1535⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨Z3390,(R Z7131 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R Z7522 u30 30),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R (R Z4882 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,Z5541,Z1802,Z1802⟩,⟨(R u124 Z2701 124),Z6458,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z270,Z3868,(R Z7674 u46 46),Z270⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨Z1970,(R Z5692 u112 112),Z1970,Z1970⟩,⟨Z2869,Z6682,Z2869,Z2869⟩⟩,⟨⟨(R Z491 u78 78),(R Z4564 u112 112),Z7803,(R Z491 u78 78)⟩,⟨(R Z1336 u122 122),(R (R Z5319 u91 91) u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2123 121),Z5806,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3204,(R Z6958 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4795 u78 78) u120 120),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R u32 (R u23 Z1561 23) 32),(R Z5443 u91 91),(R u32 (R u23 Z1561 23) 32),(R u32 (R u23 Z1561 23) 32)⟩,⟨(R Z2320 u46 46),Z6074,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3451,(R Z7168 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R Z7574 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4914 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z5564 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6522 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u87 87),(R Z3973 u78 78),(R Z7701 u46 46),(R Z332 u87 87)⟩,⟨(R u23 Z1152 23),(R Z5111 u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2007,Z5723,Z2007,Z2007⟩,⟨(R u57 Z2926 57),Z6767,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4693 u120 120),(R (R Z7837 u46 46) u47 47),(R Z545 u91 91)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2169,(R (R Z5833 u109 109) u120 120),Z2169,Z2169⟩,⟨(R Z3259 u123 123),(R (R Z7000 u30 30) u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z750,(R Z4815 u78 78),Z750,Z750⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R Z5465 u91 91) u109 109),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6162,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3528,(R (R Z7253 u30 30) u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R Z7619 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z4972 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),Z5586,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2754 53),(R Z6561 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4029 u78 78),(R (R Z7747 u30 30) u64 64),(R u80 (R u68 Z377 68) 80)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5149 u109 109),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2026,(R Z5749 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2956 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4742 u78 78),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R Z1472 u30 30),(R Z5382 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2215 u47 47),(R Z5859 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3341,(R Z7085 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4845 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5487 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2583,(R Z6278 u46 46),Z2583,Z2583⟩,⟨Z3577,Z7332,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R Z7384 u46 46),(R u1 Z17 1)⟩,⟨Z913,(R (R Z4868 u78 78) u109 109),Z913,Z913⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R Z2663 u123 123),Z6422,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3830,Z7653,(R u65 Z219 65)⟩,⟨Z1107,(R Z5040 u112 112),Z1107,Z1107⟩,⟨Z1955,(R Z5676 u120 120),Z1955,Z1955⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6638 u46 46),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z452,(R Z4366 u91 91),(R Z7783 u46 46),Z452⟩,⟨Z1312,(R Z5177 u112 112),Z1312,Z1312⟩,⟨(R (R Z2081 u112 112) u120 120),Z5782,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6889,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4766 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5417,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2264,(R Z6018 u47 47),Z2264,Z2264⟩,⟨Z3417,(R (R Z7136 u30 30) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R Z7529 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4887 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5546,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6470,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z7681 u64 64),(R Z279 u78 78)⟩,⟨Z1126,(R Z5092 u91 91),Z1126,Z1126⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R Z2881 u64 64),(R (R Z6700 u46 46) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z509,Z4601,(R (R Z7812 u46 46) u47 47),Z509⟩,⟨(R Z1340 u122 122),(R (R Z5323 u91 91) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2140,(R Z5813 u120 120),Z2140,Z2140⟩,⟨(R Z3209 u122 122),(R Z6972 u30 30),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4801 u78 78) u91 91),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1565,(R Z5448 u91 91),Z1565,Z1565⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6094,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3456,(R Z7184 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,Z7582,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z4951,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),(R Z6537 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3987 u78 78),(R (R Z7729 u46 46) u64 64),(R u4 Z340 4)⟩,⟨Z1182,Z5129,Z1182,Z1182⟩,⟨Z2011,(R (R Z5728 u109 109) u120 120),Z2011,Z2011⟩,⟨(R u121 Z2939 121),(R Z6805 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4706,(R (R Z7845 u46 46) u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1400 32),(R Z5356 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2177,(R Z5841 u112 112),Z2177,Z2177⟩,⟨(R u124 Z3291 124),(R Z7008 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R Z4819 u78 78) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5472 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6198,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3536,(R Z7262 u47 47),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3783,(R (R Z7629 u46 46) u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4993,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R Z5656 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4045 u78 78),(R (R Z7758 u30 30) u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5153 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5757 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3013 57),(R Z6852 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z603,(R Z4746 u78 78),Z603,Z603⟩,⟨Z1478,Z5389,Z1478,Z1478⟩,⟨Z2220,(R Z5871 u120 120),Z2220,Z2220⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨Z873,(R Z4850 u78 78),Z873,Z873⟩,⟨Z1729,(R (R Z5492 u91 91) u112 112),Z1729,Z1729⟩,⟨Z2602,Z6354,Z2602,Z2602⟩,⟨Z3591,(R Z7342 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7393 u46 46),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4872 u78 78) u120 120),Z917,Z917⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨Z2670,(R Z6446 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z242,Z3835,(R Z7657 u47 47),Z242⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨Z1962,(R Z5682 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R Z6657 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,(R Z4395 u112 112),(R Z7787 u46 46),Z462⟩,⟨Z1317,(R Z5183 u120 120),Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R (R Z5789 u109 109) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6907 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4787 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5422 u91 91),Z1553,Z1553⟩,⟨(R u124 Z2276 124),Z6038,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3424,(R Z7144 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R Z7551 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z4893 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5553,Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z6489 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z290,Z3880,(R (R Z7686 u47 47) u64 64),Z290⟩,⟨(R u23 Z1134 23),(R Z5100 u91 91),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1978,Z5707,Z1978,Z1978⟩,⟨(R Z2885 u64 64),Z6718,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z517,(R Z4645 u109 109),(R Z7823 u46 46),Z517⟩,⟨Z1349,Z5329,Z1349,Z1349⟩,⟨(R Z2158 u46 46),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6978 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u80 Z740 80),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u80 Z740 80),(R u80 Z740 80)⟩,⟨(R u23 Z1571 23),(R Z5453 u91 91),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2444,Z6121,Z2444,Z2444⟩,⟨Z3489,(R Z7228 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R (R Z7594 u30 30) u47 47),(R u4 Z157 4)⟩,⟨Z1018,(R Z4957 u91 91),Z1018,Z1018⟩,⟨(R u68 Z1857 68),(R Z5573 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z6545 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4005 u78 78),(R Z7735 u30 30),(R u4 Z353 4)⟩,⟨(R u23 Z1189 23),(R Z5134 u120 120),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2016,(R Z5733 u112 112),Z2016,Z2016⟩,⟨(R u121 Z2943 121),Z6820,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4716 u120 120),(R (R Z7851 u46 46) u64 64),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),(R Z5366 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2186 u122 122),(R Z5846 u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3321,(R Z7030 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R Z4825 u78 78),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u1 Z1666 1),(R Z5476 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6222 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R (R Z7289 u46 46) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,Z7634,(R u1 Z176 1)⟩,⟨Z1082,(R Z5013 u109 109),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z5661,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R Z6586 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4063 u91 91),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),Z5159,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2039,(R Z5763 u109 109),Z2039,Z2039⟩,⟨(R u124 Z3096 124),(R Z6865 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z609,(R Z4752 u78 78),Z609,Z609⟩,⟨Z1490,(R Z5396 u109 109),Z1490,Z1490⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4854 u78 78),Z885,Z885⟩,⟨Z1738,(R Z5497 u91 91),Z1738,Z1738⟩,⟨(R Z2611 u122 122),Z6382,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R Z7353 u30 30),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7495,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4877 u78 78) u109 109),Z941,Z941⟩,⟨Z1791,(R Z5535 u112 112),Z1791,Z1791⟩,⟨(R Z2690 u60 60),(R Z6454 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z250,Z3841,(R Z7663 u46 46),Z250⟩,⟨Z1118,(R Z5081 u112 112),Z1118,Z1118⟩,⟨Z1966,(R Z5687 u112 112),Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z6666,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z482,(R Z4408 u120 120),(R Z7794 u47 47),Z482⟩,⟨Z1325,(R Z5189 u120 120),Z1325,Z1325⟩,⟨(R u57 Z2102 57),(R (R Z5798 u112 112) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3183 u30 30) u46 46),Z6920,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z717,(R (R Z4791 u78 78) u109 109),Z717,Z717⟩,⟨(R u32 Z1557 32),(R Z5426 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2290 u112 112),(R Z6061 u30 30),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3430,(R Z7162 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,(R (R Z7565 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4899 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5558,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6496 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z322,Z3884,(R (R Z7693 u30 30) u46 46),Z322⟩,⟨(R u23 Z1143 23),(R Z5107 u109 109),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2001 u47 47),Z5716,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4659 u112 112) u120 120),(R (R Z7831 u47 47) u64 64),(R Z540 u91 91)⟩,⟨Z1358,(R Z5333 u112 112),Z1358,Z1358⟩,⟨Z2163,(R Z5826 u109 109),Z2163,Z2163⟩,⟨Z3246,(R Z6992 u30 30),Z3246,Z3246⟩⟩,⟨⟨Z745,(R (R (R Z4809 u78 78) u91 91) u120 120),Z745,Z745⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5459 u91 91),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6142,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3496,(R Z7238 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3760,(R Z7601 u46 46),(R u68 Z162 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4961 u91 91),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u68 Z1863 68),Z5579,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4011 u78 78),(R Z7739 u30 30),(R u68 Z367 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5142,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2022,(R Z5739 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2952 57),(R Z6835 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4737 u78 78),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1464,(R Z5374 u109 109),Z1464,Z1464⟩,⟨Z2198,(R Z5853 u120 120),Z2198,Z2198⟩,⟨Z3333,(R Z7036 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4841 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5482 u91 91) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2575,Z6262,Z2575,Z2575⟩,⟨Z3570,(R Z7316 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3801,(R Z7644 u30 30),(R u1 Z186 1)⟩,⟨(R Z1098 u30 30),(R Z5022 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z6606,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4293,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5166 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,(R Z5768 u112 112),Z2052,Z2052⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z6874 u46 46),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z620,(R Z4757 u78 78),Z620,Z620⟩,⟨Z1498,(R Z5402 u112 112),Z1498,Z1498⟩,⟨(R Z2239 u123 123),Z5986,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3382,(R Z7124 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z890,(R Z4859 u78 78),Z890,Z890⟩,⟨Z1749,(R Z5502 u91 91),Z1749,Z1749⟩,⟨Z2635,(R Z6398 u64 64),Z2635,Z2635⟩,⟨Z3616,(R (R Z7361 u30 30) u64 64),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40204 ok40204)
