import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 14764802128) (lf 90117)) (node (lf 8412490009117514285188) (lf 13825343566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543875) (lf 124809334849548) (lf 15369543875) (lf 15369543875)) (node (lf 614443) (lf 1153011674492731412) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 12483338298) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 1144001175227154462) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970471896088716) (lf 124809335046180) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1859795) (lf 855766397941694486) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 116557158711342) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 125351842578478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 990910679573102740) (lf 972881979761164350) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3449251) (lf 8191183122324250886182) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853586) (lf 98967589650476) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107757) (lf 963883575995449422) (lf 8389107757) (lf 8389107757)) (node (lf 105785658228184424395685918) (lf 140746884448268) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 1153024871048380472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 126455112851590) (lf 138552827412566) (lf 126455112851590) (lf 126455112851590)) (node (lf 127007486189767) (lf 124804100063246) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023323630321834) (lf 846758099175309332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 786439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 9297969755648862617644) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 846773493613166640) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248755897) (lf 7969786158045244817434) (lf 17248755897) (lf 17248755897))) (node (node (lf 7822230218758660702340) (lf 117656670355510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 8486430114392524308532) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 140752723689542) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 828759093828583472) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870935) (lf 13825065006) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 1144027563506401358) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 693632413309550606) (lf 843875) (lf 843875)) (node (lf 3375425) (lf 120958627938360) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 139653278580836) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 124804502716436) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 6789095455934860443670) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044522893318) (lf 16912539772) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703057) (lf 1035922479812231212) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 846777891659677752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1711436586065756220) (lf 140752253567002) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963853893275631750) (lf 117656804655190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 102262098051126) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 140752723886174) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 855780691592855600) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 12080382004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 125351037239386) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062975421309026468) (lf 7305739393590442262542) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440975) (lf 140750105477180) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598041) (lf 10604306462) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 86867861487646) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695947) (lf 846761398985261082) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510992432) (lf 7010555464011580047382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 401425) (lf 1035914784774340638) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 102262098051118) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 1022425979681292348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141304358887647) (lf 846766896878944292) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14563877015) (lf 94568603549726) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 927843784262795322) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034719) (lf 8191147079233580695564) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162407) (lf 999895880608383024) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 17046683702) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1144039658134306916) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 999920073085534222) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342681) (lf 1153040264614051902) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3457383) (lf 999920078051590232) (lf 155655)) (node (lf 1368103) (lf 14227816532) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 1022401787338113038) (lf 15369674949) (lf 15369674949)) (node (lf 2056429) (lf 7010555462912068419604) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 13825515598) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 1144001175227203614) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 1022418281623388198) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566565) (lf 120956346040342) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 8926216238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1135033558256893998) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 140754334236734) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 855775194034716710) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 113256140849230) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699514015) (lf 5682272792713718054926) (lf 140202699514015) (lf 140202699514015)) (node (lf 3522871) (lf 855785091249979448) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 15435874394) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1022407285298987028) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 8191210134026410508308) (lf 7584194605) (lf 7584194605))) (node (node (lf 1206988890464952324) (lf 15301927012) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 34637770711055) (lf 1135001672419295276) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 1022421580829409328) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1769656) (lf 6936804518712649908250) (lf 1769656) (lf 1769656))) (node (node (lf 47832447000599) (lf 8926396470) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 98963563429940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 15234564176) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326223) (lf 828759095439196208) (lf 3326223) (lf 3326223))) (node (node (lf 87421577519247) (lf 786478) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 1035944470044786772) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 1153006176531857422) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 140749837238328) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 16912449648) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 846759199962005526) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 8191048005539336503318) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 17046757502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879678096) (lf 1144008871808729132) (lf 11879678096) (lf 11879678096)) (node (lf 6107603027) (lf 1022424879901212728) (lf 6107603027) (lf 6107603027)) (node (lf 141304224522429) (lf 6936768495413189017636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677910037) (lf 8926396512) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 1135020364117164086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 7231790286609372577804) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 855780693203468336) (lf 3277083) (lf 3277083))) (node (node (lf 253969) (lf 138550545711156) (lf 253969) (lf 253969)) (node (lf 139650796044446) (lf 138546787516506) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798918) (lf 828740403741523982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 140752253845564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253511) (lf 376837) (lf 1253511) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 7600896314765679738910) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 124804905173018) (lf 13893197963) (lf 13893197963)) (node (lf 958547) (lf 990888685111476246) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 94566925844524) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 113256140750894) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1022435875286089788) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061709118554334) (lf 140748494864420) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1269787) (lf 102265185058846) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 963872582355566650) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701903) (lf 990893082486964236) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391789) (lf 8191327243009885143088) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 12482986042) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 138001326563388) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960214593576) (lf 6936651393026784149524) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473755) (lf 140750239891518) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 140752388325470) (lf 286739)) (node (lf 56628540203047) (lf 14227996756) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1022418280012775438) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056431) (lf 8191147083631627206676) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 14228168788) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 954857684640055340) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104501263) (lf 1022424878693253158) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 140752253534230) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981044251920580612) (lf 138547391594542) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 963869282075590708) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 124809335308356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260681) (lf 1153025969352065062) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (node (lf 1135011022429913260) (lf 113257214640206) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943691934) (lf 7010438366023221690382) (lf 139652943691934) (lf 139652943691934)) (node (lf 3359035) (lf 891813886658396216) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 15301640288) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 846758100450377748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 999880487445594132) (lf 16980484325) (lf 16980484325))) (node (node (lf 11611021453) (lf 15436144742) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 927836088755142700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 1022435874480783408) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007707) (lf 7969849208440028119066) (lf 1007707) (lf 1007707))) (node (node (lf 84023517438318590189256710) (lf 1026922978548154426) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 9371972909123995729972) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1022439175700070488) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 7305757426680649449520) (lf 3277077) (lf 3277077))) (node (node (lf 122606218076303) (lf 16912449582) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 117655261102166) (lf 34638576148527) (lf 34638576148527)) (node (lf 64328477483045) (lf 990883187016384526) (lf 64328477483045) (lf 64328477483045)) (node (lf 3342661) (lf 1153025970828460092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 6862963501421172195358) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 124804636737558) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 6789140491931134230550) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 837756401035460638) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1144013269854748718) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1022439173552586808) (lf 14295916739) (lf 14295916739)) (node (lf 1153060609606779068) (lf 1153018272636338212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 204821) (lf 1135032459349426276) (lf 204821) (lf 204821)) (node (lf 94905178124557991190806554) (lf 7516979254) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 738667311682322444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 1153029268558086192) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471254298640) (lf 14227767350) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 516157) (lf 1135032458745249888) (lf 516157) (lf 516157)) (node (lf 130857387704518) (lf 7305766415188206534670) (lf 130857387704518) (lf 130857387704518)) (node (lf 3424597) (lf 8191246185913173721150) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 12080021509) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 927828392173748254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611397) (lf 1022408385884373028) (lf 15906611397) (lf 15906611397)) (node (lf 974899) (lf 6936804516513626652694) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 94566926254124) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 117653784674350) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510599237829) (lf 103361073143868) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555359906676926) (lf 6789194543922755797030) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50031738707987) (lf 10603937822) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 102262098362426) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 1153024868095590412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359023) (lf 140752253747248) (lf 3359023) (lf 3359023))) (node (node (lf 95119098552483) (lf 12483166266) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 1022408384273760268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 6493992585651732906004) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 140750642544708) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 14362083414) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 1022425976594284558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 7010591491709087449108) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 1089626) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1135001672419229740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 124809335062566) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 6789194537325686030362) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 1026919680013271092) (lf 117108257235091) (lf 117108257235091)) (node (lf 846777897163571348) (lf 837768494254080052) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610110881991) (lf 124807857963078) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 140748629278758) (lf 3195149) (lf 3195149))) (node (node (lf 4228112399) (lf 139649520484396) (lf 4228112399) (lf 4228112399)) (node (lf 138551150149804) (lf 9298185947122674466894) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288977) (lf 1153003977508569102) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 999900278654894136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 17046683744) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 124804502519828) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 140752253517844) (lf 16980484269) (lf 16980484269))) (node (node (lf 81604190059559036492267526) (lf 1106032) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 94565516967980) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 140749300326448) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056379) (lf 999883785980477466) (lf 2056379) (lf 2056379))) (node (node (lf 118208171548823) (lf 963883579015348302) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 9372080995515052818484) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438467608) (lf 15235514472) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 8191201142220318539824) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592727) (lf 113261777895476) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705583) (lf 1026938370301657174) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 7969786151448175050766) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260743) (lf 1153030368875036732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 9060614149) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 86868935163934) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 1022407285701640218) (lf 6107553867) (lf 6107553867)) (node (lf 139654017630414) (lf 7305658333195195957270) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5435957263) (lf 86870344810526) (lf 5435957263) (lf 5435957263)) (node (lf 3691405347) (lf 138546787041326) (lf 3691405347) (lf 3691405347)) (node (lf 963886882651390098) (lf 1022421581634715708) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14093884496544902529086) (lf 990893084097576996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 729113) (lf 138547391594608) (lf 729113) (lf 729113)) (node (lf 103916399648939) (lf 126451354222646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 891809490222497840) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 15301640246) (lf 11476967587) (lf 11476967587)) (node (lf 499769) (lf 139646433362016) (lf 499769) (lf 499769)) (node (lf 62129454243941) (lf 1153025967741452302) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178841) (lf 999903577189777470) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 1089590) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 963857188119035934) (lf 97318390292621) (lf 97318390292621)) (node (lf 129757137682628) (lf 1022424878559035428) (lf 129757137682628) (lf 129757137682628)) (node (lf 111830139851395718072385586) (lf 828744801788035094) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 98964972404782) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 6443188270) (lf 33538661720085) (lf 33538661720085)) (node (lf 990910679573217476) (lf 140754334220348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195139) (lf 792724800862027814) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 10604118046) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 1144016568390123578) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 1153040261258608652) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522863) (lf 7010609525898806263864) (lf 3522863) (lf 3522863))) (node (node (lf 99517413531813) (lf 117661569302606) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1022424876948422668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 7231862348601457147924) (lf 909355) (lf 909355)) (node (lf 3490145) (lf 140750776762438) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 17181671504) (lf 155653)) (node (lf 8412526037914533249156) (lf 138552290541646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 124803965845516) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133264657432618) (lf 6936723450620822208532) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 12482723847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1026907583170740254) (lf 97318390243469) (lf 97318390243469)) (node (lf 129757137633420) (lf 124805576458276) (lf 129757137633420) (lf 129757137633420)) (node (lf 1859763) (lf 990896381692985366) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 117653515911173) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 1135032458745249838) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022435875420307518) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 828753597881057318) (lf 3482023) (lf 3482023))) (node (node (lf 102265185853578) (lf 11543167020) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570810925) (lf 963883576398102606) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579599) (lf 5534689832924518449166) (lf 140202699579599) (lf 140202699579599)) (node (lf 3408183) (lf 855785089639366712) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 139652339056726) (lf 126455045701766) (lf 126455045701766)) (node (lf 127008023060679) (lf 140752723230734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 846758100785922068) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 1106016) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 9371756731943835041836) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491791) (lf 1022420481317765168) (lf 131406606491791) (lf 131406606491791)) (node (lf 2097368) (lf 990888685379911706) (lf 2097368) (lf 2097368))) (node (node (lf 954862087049461892) (lf 8926265398) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930775) (lf 927840486801653812) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 124809065988176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7969822198936891752496) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 14227767342) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 116555749474388) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 990876589946519566) (lf 811075) (lf 811075)) (node (lf 3408193) (lf 140752253812792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 15435956326) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 140752723279892) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 7010456384819777716246) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124972175) (lf 17046683653) (lf 113810124972175) (lf 113810124972175)) (node (lf 91882494582086001678942224) (lf 9298194935630231552044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716473473078722576) (lf 1022420481854636088) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1711436586065690684) (lf 999883786651680794) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191877664902) (lf 117656670568534) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 1144016568389681206) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 17181728872) (lf 14564368585) (lf 14564368585)) (node (lf 3162395) (lf 7969849220534656024624) (lf 3162395) (lf 3162395))) (node (node (lf 999903581552459918) (lf 125356405981236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866527) (lf 7516979290) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 828740402130911246) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 8191327249606954909756) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598057) (lf 11543085061) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1026907583170396190) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 1022420479841370138) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510795824) (lf 7231916392896497319958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 663569) (lf 86870344990750) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 1144016568389681198) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 103360737443900) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304358887615) (lf 1153024869706203172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393365) (lf 10603577374) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 927843785336537146) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001999) (lf 1153018271025725452) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 96764003221552) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 113262180548666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1135033558256975974) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 140752253468686) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359067) (lf 999920076306759742) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 140752254074968) (lf 548871)) (node (lf 30239724216359) (lf 14227865684) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 1022407284896333838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941707) (lf 7231916391796985692180) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 13825064967) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1035914783230836766) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 846767996055027750) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 999881586957221910) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 8926265390) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 138546787516462) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 1022425980218163268) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7969849215037097885734) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021037) (lf 113257214591054) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943757518) (lf 6493929531958414721038) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178809) (lf 1153025970560024632) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 917594) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 1022408384810631188) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 855765300040679444) (lf 8389501029) (lf 8389501029))) (node (node (lf 95117487743115) (lf 15435874309) (lf 95117487743115) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 7822257251347178405932) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770998050958) (lf 1022424879364341808) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181638840) (lf 7010609509406131847194) (lf 17181638840) (lf 17181638840))) (node (node (lf 47832446984211) (lf 9060614198) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 1135006070466150452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962077846) (lf 17181728848) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178773) (lf 1153022671488221232) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031895) (lf 15301640238) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228243487) (lf 1135023662652325972) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 6789140487533087719438) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 855787288662622268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 17046683760) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022420479572934678) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 693636812966674454) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 774706006252159006) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879645328) (lf 1026919677798285358) (lf 11879645328) (lf 11879645328)) (node (lf 6107619411) (lf 1022425979412856888) (lf 6107619411) (lf 6107619411)) (node (lf 139104127525053) (lf 7010555471708161441828) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 204823) (lf 138547391594592) (lf 204823) (lf 204823)) (node (lf 94905178124558541550665754) (lf 116555749425206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002698) (lf 666609717644263436) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 1153025970023153712) (lf 3178785) (lf 3178785))) (node (node (lf 794655) (lf 139650057355316) (lf 794655) (lf 794655)) (node (lf 139650796044446) (lf 139646433362010) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 846754800640425998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 1153043563014766652) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 1089582) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 837756398552432670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832722117) (lf 1022435873004388378) (lf 14832722117) (lf 14832722117)) (node (lf 958515) (lf 8191147084731138834454) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 94566925910060) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 113257214492718) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530389) (lf 120958896332860) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153061709118554302) (lf 120957285761060) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50029859659795) (lf 113260301500446) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224218816401005428890) (lf 102261024571450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689936415) (lf 8191183108030599725068) (lf 53332689936415) (lf 53332689936415)) (node (lf 3440941) (lf 1153040263674527792) (lf 3440941) (lf 3440941))) (node (node (lf 88253503491431971867082756) (lf 12483035194) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1022395190134030348) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 7969669061156398088212) (lf 909421) (lf 909421)) (node (lf 3490139) (lf 891820485338775620) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 17181671528) (lf 548883)) (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 846754801915494414) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 792714905257377812) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 14227767303) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 94564442816556) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 1022425978204897318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852433461) (lf 999881587628425238) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 139646903238702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 98963563135028) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1022439174357893188) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293449) (lf 140748629082150) (lf 3293449) (lf 3293449))) (node (node (lf 2080563215) (lf 126455380754476) (lf 2080563215) (lf 2080563215)) (node (lf 138551150198964) (lf 1135020364117311566) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018385) (lf 675618014800035854) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 990900782021263416) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 15435874400) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1022420479438716948) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941733) (lf 140747421122580) (lf 1941733) (lf 1941733))) (node (node (lf 774698310208405636) (lf 917509) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 8486457131592242069548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 124809335144496) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007675) (lf 8191210137324945391642) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546404981246148614) (lf 102263507779642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 9298194940028278063156) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 124809066119256) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293461) (lf 846773492338098224) (lf 3293461) (lf 3293461))) (node (node (lf 122608365592731) (lf 17046683694) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148511) (lf 1144031961552732246) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 6936768483318561112078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 882808886426894396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 86870344318983) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 774706003769131038) (lf 3959775243) (lf 3959775243)) (node (lf 118760746303684) (lf 1022435872735952918) (lf 118760746303684) (lf 118760746303684)) (node (lf 17114718439) (lf 990882088041611286) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 927828393717252126) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 102258474139694) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 124806918635576) (lf 14295916691) (lf 14295916691)) (node (lf 1139548160517701820) (lf 6936804524210208047140) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 138546787385398) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 1153011673955860492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326241) (lf 891809488611885104) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 14362001462) (lf 2617548835) (lf 2617548835)) (node (lf 516153) (lf 1144039658134208608) (lf 516153) (lf 516153)) (node (lf 130857387704486) (lf 855761999895183374) (lf 130857387704486) (lf 130857387704486)) (node (lf 3408215) (lf 1153030369009254462) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384581) (lf 12080685108) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 9298086841542593069086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832672909) (lf 1022418281489170468) (lf 14832672909) (lf 14832672909)) (node (lf 811091) (lf 828744800177422358) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 117654187327534) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237781) (lf 124807187071036) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249067261) (lf 6936768496512700645414) (lf 17249067261) (lf 17249067261))) (node (node (lf 50031738707979) (lf 10603986974) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124077) (lf 1135009369001033786) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938719) (lf 7969849200743446724620) (lf 52232909938719) (lf 52232909938719)) (node (lf 3408175) (lf 999895881279586352) (lf 3408175) (lf 3408175))) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022413881831981068) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 6789140490831622602772) (lf 909411) (lf 909411)) (node (lf 3375457) (lf 140750776565830) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 92370185240710) (lf 125358687682646) (lf 92370185240710) (lf 92370185240710)) (node (lf 98531217821735768226848774) (lf 124804099866638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056395) (lf 828743700665794580) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 1106010) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1144008871808188460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 124805710676006) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986798679) (lf 6936768489915630878746) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136316053) (lf 1035926879402246196) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 9297996781644673400884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 1022435875957178438) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 6936804530807277813808) (lf 3244301) (lf 3244301))) (node (node (lf 6375596047) (lf 12080021550) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 1035941171509903438) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 6493947546356924235790) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 140749837041720) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 126459138850916) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1022435872601735188) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 999880488116797460) (lf 1941677) (lf 1941677))) (node (node (lf 81605370651179753903570950) (lf 16912449541) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703087) (lf 1135001672419639340) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192721) (lf 140752723509296) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072701) (lf 140747823775770) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 1026933973664432206) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 954865381221548086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210304249880) (lf 17181728988) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227927) (lf 846773493948710960) (lf 3227927) (lf 3227927))) (node (node (lf 122608365592719) (lf 116560312827956) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 1035945569556414550) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 990888684574605326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 972880879511273532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335889) (lf 10603446277) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 1144001175226794014) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 1022408385213284378) (lf 5302214667) (lf 5302214667)) (node (lf 62129722695761) (lf 747680006884605974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 139277) (lf 86870479028254) (lf 139277) (lf 139277)) (node (lf 3691405331) (lf 139646432886830) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 882808887701962812) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 828752498369429540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155865) (lf 138547525812336) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1144040757645852726) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 792710505600253964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 1153030368069730352) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 15435874358) (lf 12013838499) (lf 12013838499)) (node (lf 499761) (lf 1035953266137808996) (lf 499761) (lf 499761)) (node (lf 57731273498665) (lf 1153030365788028942) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 140750239694910) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 442375) (lf 1646737) (lf 1646737)) (node (lf 103915460059301) (lf 9371909846634584522782) (lf 103915460059301) (lf 103915460059301)) (node (lf 120959836651660) (lf 1022425978070679588) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056419) (lf 846759198686937110) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 8925921326) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 7516930094) (lf 64325524299797) (lf 64325524299797)) (node (lf 990910679573217428) (lf 1022424880303865918) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3227907) (lf 1153018272770555942) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776331) (lf 138549069316126) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 999920072951316492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 846777890384609336) (lf 3309873) (lf 3309873))) (node (node (lf 125905692598437) (lf 13825163342) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910847266820) (lf 1022425976460066828) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 811083) (lf 738671708118220820) (lf 811083) (lf 811083)) (node (lf 3514795) (lf 120960775290960) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 140752387293264) (lf 548869)) (node (lf 8412526040113556504708) (lf 139651802185806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295834821) (lf 1022398488803180558) (lf 14295834821) (lf 14295834821)) (node (lf 1958125) (lf 6789194534027151147028) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 12483354682) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 86868935573534) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 140752723410980) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 117656670355502) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 1144039658134208558) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 124807321288766) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 846767994779959334) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 102266124582956) (lf 102264984453258) (lf 102264984453258)) (node (lf 11658900734477227950124) (lf 963883577471844430) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 122609976598687) (lf 8191020979543525720078) (lf 122609976598687) (lf 122609976598687)) (node (lf 3424567) (lf 7969849224932702535736) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 786522) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 140754333843470) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 1153024868632461332) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 15301640197) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 954857684640120876) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770998051014) (lf 846773495223779376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2097336) (lf 8191147086930162090010) (lf 2097336) (lf 2097336))) (node (node (lf 954862087250813060) (lf 125353251864630) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772698647) (lf 9298086853637220974644) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176198) (lf 15235514448) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244303) (lf 990893084902883376) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 14362001454) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 116555749523540) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 8191048001141289992206) (lf 811043) (lf 811043)) (node (lf 3522881) (lf 999900279326097464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1022401787874983958) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 693636811356061718) (lf 7584210991) (lf 7584210991))) (node (node (lf 113810124955787) (lf 17046741118) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 9371981911925203976236) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 855785090914435128) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 140747823972378) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191810515078) (lf 8926396506) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064487963) (lf 113256140750902) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 6493920523659648335884) (lf 14564368537) (lf 14564368537)) (node (lf 3195163) (lf 990896383437815856) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552427150) (lf 126455917625396) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819316894) (lf 139646433230938) (lf 12819316894) (lf 12819316894)) (node (lf 65427989127239) (lf 990893082621181966) (lf 65427989127239) (lf 65427989127239)) (node (lf 3490127) (lf 1153040264479834172) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1035914782559354910) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663115) (lf 1022424877887946778) (lf 1663115) (lf 1663115)) (node (lf 974965) (lf 792716003158392854) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 1134993976442454046) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 963883575726948398) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486509076) (lf 124807186874428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141304358756543) (lf 855774094523088932) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877013) (lf 98966650126366) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 8412670162993851039802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701911) (lf 6936804511016068513804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 140749300170800) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9372081023002843512934) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 1153043559927758862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 140752253861950) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 1153043564893814872) (lf 155659)) (node (lf 30239724199971) (lf 125358553464916) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1022408384407977998) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 792714903646765076) (lf 1941675) (lf 1941675))) (node (node (lf 5033385995) (lf 13825531982) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 1134993975838375966) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1022420480646676518) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566517) (lf 140747555340310) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801122323) (lf 125353251864622) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 139646433361966) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 124807723745348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 990896382766727206) (lf 3211529) (lf 3211529))) (node (node (lf 2080595983) (lf 11543461932) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971885) (lf 1144027563506221134) (lf 139100905971885) (lf 139100905971885)) (node (lf 122609909481630) (lf 6789077437138304417806) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277113) (lf 882806687403638840) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 16912449626) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1022413882368851988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 1153025968144105492) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940491) (lf 15436128358) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 837764096207568940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770998018190) (lf 1022425978875985968) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1024123) (lf 1153024869035114522) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 138547391594550) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 1026919678603984948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 124809335472216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195157) (lf 7010609521500759752752) (lf 3195157) (lf 3195157))) (node (node (lf 122606218076311) (lf 15435874350) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 1144030862041284692) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 738668411193950222) (lf 1859747) (lf 1859747)) (node (lf 3227973) (lf 8191210156016643063868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1022424877619511318) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 1153006177068728342) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394321764486) (lf 86870344450078) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 98963563118638) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586627) (lf 124806918438968) (lf 6107586627) (lf 6107586627)) (node (lf 1153060609606910172) (lf 990888686051000356) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3825410071) (lf 125353251962980) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 117655261069366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002650) (lf 6493929530858903093260) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211553) (lf 882802289357127728) (lf 3211553) (lf 3211553))) (node (node (lf 794649) (lf 12482723894) (lf 794649) (lf 794649)) (node (lf 17047216286) (lf 1144052852273938522) (lf 17047216286) (lf 17047216286)) (node (lf 108203214782563297027211302) (lf 8191201123528620867598) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260753) (lf 140750105673788) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 376839) (lf 1646727) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 837756399626174494) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624713357) (lf 124809334964250) (lf 13624713357) (lf 13624713357)) (node (lf 974947) (lf 792716004769005590) (lf 974947) (lf 974947))) (node (node (lf 96766755192972) (lf 837764097616855084) (lf 96766755192972) (lf 96766755192972)) (node (lf 1482805) (lf 1135020364117164078) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 999902478013808700) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118423230) (lf 140752253648932) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50029859659787) (lf 116558836432926) (lf 50029859659787) (lf 50029859659787)) (node (lf 9224227823600260169882) (lf 102262098313274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701855) (lf 828739304229896204) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 999920075367235632) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 125356808634426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1022398488668962828) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 8191029990041315360788) (lf 893027) (lf 893027)) (node (lf 3539291) (lf 140750642348100) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 140752387375198) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022420479036063758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 1153018271562596372) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 14228185172) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1026915279751725100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 124805710479398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800679) (lf 1153043560464629782) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 139647037456430) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 1135006070465806388) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 124807723941956) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 8191327237512327004198) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 11543642156) (lf 4228112407) (lf 4228112407)) (node (lf 138551150198956) (lf 1144027563506270286) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 990874390923231246) (lf 6510338137) (lf 6510338137)) (node (lf 3440955) (lf 8191246182614638837816) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 917600) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 1022424877485293588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 8191327227616722354196) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1089648) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 954857686519414828) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1022439173015715888) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072827) (lf 1153025968546758682) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546408279848181766) (lf 102263641997370) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655849) (lf 1135006070466281524) (lf 3825655849) (lf 3825655849)) (node (lf 103971162662587912732344344) (lf 140752723837016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326229) (lf 7969840213335401267248) (lf 3326229) (lf 3326229))) (node (node (lf 105014031999119) (lf 12080037940) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 117655261151318) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 7010555459613533536270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 1153029269363392572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 113258757996549) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 9297933719155262193694) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 124809334931478) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 738672809240461334) (lf 16040911055) (lf 16040911055))) (node (node (lf 139279) (lf 963857190602063902) (lf 139279) (lf 139279)) (node (lf 3557187619) (lf 116553870131246) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 140752723574840) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 7010591500505180471332) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 126451354222599) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 125351842578486) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353237) (lf 6789194529629104635916) (lf 16980353237) (lf 16980353237)) (node (lf 3391779) (lf 7969885249331675054128) (lf 3391779) (lf 3391779))) (node (node (lf 87650737709102135901454371) (lf 737334) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 516145) (lf 1135033558256894048) (lf 516145) (lf 516145)) (node (lf 127008761233574) (lf 990896381156114446) (lf 127008761233574) (lf 127008761233574)) (node (lf 3424599) (lf 972881979022901310) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 12080021511) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 954849989938020382) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 846766896543399972) (lf 15906414733) (lf 15906414733)) (node (lf 811059) (lf 990893083158052886) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 94566926385196) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 117655261069358) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 140750105632828) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249059068) (lf 990888686185218086) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404224882845061103626) (lf 125354929586206) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8389107771) (lf 1026922977138868282) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451407) (lf 990896381021896716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440943) (lf 1153043562209460272) (lf 3440943) (lf 3440943))) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868501719538221060) (lf 1022418279878557708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007727) (lf 6936714443421567451156) (lf 1007727) (lf 1007727)) (node (lf 3408225) (lf 140752253927494) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 126458199326806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 1022435872199081998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056363) (lf 828743702276407316) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 786437) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 6862999537914772619308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491847) (lf 140752723427366) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986798647) (lf 7010555466210603302938) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 98964972896308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 9371783757939645825076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441649815) (lf 124809335324742) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 7010591507102250238000) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 442414) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 9298194954321929224270) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 6789095451536813932558) (lf 1859683) (lf 1859683)) (node (lf 3309885) (lf 8191327247407931654200) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 15301738596) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 124809334915092) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 140747421319188) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 16912523388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1144008871808598060) (lf 7583703085) (lf 7583703085)) (node (lf 12396644407632502259728) (lf 140749300523056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711436586065756268) (lf 999920073890840602) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 1026937272199315540) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622761) (lf 102261024309302) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 17181925596) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 1153024870511509552) (lf 3277079) (lf 3277079))) (node (node (lf 855771350710796430) (lf 117659824472116) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216672815) (lf 1135024762163953750) (lf 69823216672815) (lf 69823216672815)) (node (lf 129757741859012) (lf 8191147080333092323342) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359055) (lf 999902477678149692) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598033) (lf 10604290078) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 810734797969588254) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 1022413882771505178) (lf 6107521091) (lf 6107521091)) (node (lf 62129454063665) (lf 6789194535126662774806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 86870344859678) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 954865381221548078) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 1022424880169648188) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544365527102) (lf 7010609514903689986084) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893333) (lf 139646903238768) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 138546787516470) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034767) (lf 7969786150348663422988) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260709) (lf 972874282441506864) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 917558) (lf 11476983971) (lf 11476983971)) (node (lf 466993) (lf 9371981942711529554020) (lf 466993) (lf 466993)) (node (lf 62129454243913) (lf 140747018469390) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227993) (lf 990910678028714046) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 1105974) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 86867861782558) (lf 95119232770189) (lf 95119232770189)) (node (lf 129755929673868) (lf 124805576261668) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056403) (lf 8191201127926667378710) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 102263507337262) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7516979246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972894631594852500) (lf 1022425979815510078) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 6936804525309719674918) (lf 3260675) (lf 3260675))) (node (node (lf 837756402512576650) (lf 139648580960286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 954876377143345230) (lf 4094074925) (lf 4094074925)) (node (lf 69825364418591) (lf 140752253452300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424565) (lf 8191201146618365050936) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 13825212494) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495683) (lf 124803965648908) (lf 13490495683) (lf 13490495683)) (node (lf 811051) (lf 990882087907393556) (lf 811051) (lf 811051)) (node (lf 3391845) (lf 140751984590928) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 17180721232) (lf 90119)) (node (lf 8412526040113757855876) (lf 117661971955796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369576645) (lf 1022399588314824718) (lf 15369576645) (lf 15369576645)) (node (lf 1941731) (lf 6936768486617095995412) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 13825064965) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1134993975838244894) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139599) (lf 1022413883576811558) (lf 44535523139599) (lf 44535523139599)) (node (lf 137454121795762) (lf 1153025968278323222) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14161240211) (lf 117653515911175) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 126451354222638) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 140752723623998) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 1153024869840420902) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 113261241024556) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 9371909873022863589454) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579551) (lf 666610817155891214) (lf 140202699579551) (lf 140202699579551)) (node (lf 3473719) (lf 8191210153817619808312) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 15301640282) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 1022401787740766228) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 855765298430066708) (lf 8389533805) (lf 8389533805))) (node (node (lf 1206973497100812292) (lf 15301910628) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34637904994319) (lf 94565516623916) (lf 34637904994319) (lf 34637904994319)) (node (lf 999912930287337614) (lf 1130506872374657072) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181638840) (lf 1153018271965249562) (lf 17181638840) (lf 17181638840))) (node (node (lf 1237015) (lf 126452763508790) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 954862084565925940) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 124809468690512) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260687) (lf 8191183127821809025072) (lf 3260687) (lf 3260687))) (node (node (lf 52228882882575) (lf 737326) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 1026937270790029396) (lf 4228309023) (lf 4228309023)) (node (lf 1876195) (lf 693632414920163342) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 1153043562746331192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 828759099802173604) (lf 139653412798566) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 990876590483390486) (lf 8523735143) (lf 8523735143))) (node (node (lf 711647915559436422) (lf 17046683655) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879678120) (lf 1135001672419770412) (lf 11879678120) (lf 11879678120)) (node (lf 5839167571) (lf 1022421581366280248) (lf 5839167571) (lf 5839167571)) (node (lf 141304224653501) (lf 6789194542823244169252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1253401) (lf 125353251864672) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 113257214492726) (lf 32439015923739) (lf 32439015923739)) (node (lf 977398781112287384) (lf 6936642381429482881036) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244315) (lf 8191210149419573297200) (lf 3244315) (lf 3244315))) (node (node (lf 253977) (lf 12080513076) (lf 253977) (lf 253977)) (node (lf 17047216314) (lf 126451354222682) (lf 17047216314) (lf 17047216314)) (node (lf 57731273252903) (lf 8191183109130111352846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 999920076172542012) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 86868935229470) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 1022425977399590938) (lf 13893198019) (lf 13893198019)) (node (lf 958563) (lf 7969786155846221561878) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 1134993976576671774) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 113255738097710) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237843) (lf 972880880249536572) (lf 121510599237843) (lf 121510599237843)) (node (lf 140203773386943) (lf 8191210142822503530532) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14564139161) (lf 10603642910) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 954865383100809274) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 7010591487311040937996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375405) (lf 990910677089189936) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 1144052852273938544) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960348811304) (lf 6789077440436839301140) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440987) (lf 1153043563148984382) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3260777) (lf 122060555485278) (lf 548875)) (node (lf 56628003266595) (lf 126458065109076) (lf 56628003266595) (lf 56628003266595)) (node (lf 47834058006599) (lf 1022413881966198798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958115) (lf 990888684977258516) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 14227767301) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1144001175227334686) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104534031) (lf 1022421580158320678) (lf 52232104534031) (lf 52232104534031)) (node (lf 7852564565) (lf 999920073622405142) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182836929063844724740) (lf 8926396462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 954862082686631988) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1022435875822960708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 8191210143922015158310) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 11543511084) (lf 4228112411) (lf 4228112411)) (node (lf 103916332548268) (lf 1035941170838765646) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652943757470) (lf 6936651389728249266190) (lf 139652943757470) (lf 139652943757470)) (node (lf 3309881) (lf 990899682509619256) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 17046683738) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 1022418280415428628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 120956211822612) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 15435874311) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 9297996777246626889772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 124806381568048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1040507) (lf 855768596964950042) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 954865384510095418) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 9298185932829023305780) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 999917871176597592) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 7231970450385677025328) (lf 3227925) (lf 3227925))) (node (node (lf 105014032031887) (lf 917550) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 117654187360342) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 7305658328797149446158) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 855787290273235004) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 774706000413687838) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 6493992586751244533782) (lf 8523735087) (lf 8523735087))) (node (node (lf 927828394254614662) (lf 86870344515614) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 1135006070465789998) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 124809335210040) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609606910140) (lf 792723701350400036) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893719) (lf 125351842578439) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 7516930102) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844702937114) (lf 6493947545257412608012) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244321) (lf 882802290967740464) (lf 3244321) (lf 3244321))) (node (node (lf 794641) (lf 13825065014) (lf 794641) (lf 794641)) (node (lf 4228358201) (lf 125351842578528) (lf 4228358201) (lf 4228358201)) (node (lf 131407143297191) (lf 1153024868229808142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 891817185193279550) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 1105966) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 9297996769550045495326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832722061) (lf 124804905369626) (lf 14832722061) (lf 14832722061)) (node (lf 974931) (lf 1153018271696814102) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 927836090164428844) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 116555749425198) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785941) (lf 1022439173821022268) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445881521099197104318) (lf 140748495061028) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50031738740763) (lf 117658348077086) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 1135009369000984634) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 7010609501709550452748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 120958091067440) (lf 3522861) (lf 3522861))) (node (node (lf 88255274414891845003001860) (lf 126456320278586) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1022407284762116108) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 675621314945531924) (lf 893003) (lf 893003)) (node (lf 3244383) (lf 1153043563551637572) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 14362034262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1022424877082640398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 6936804515414115024916) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 14362402902) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 94565516558380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 1022435873809694758) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 140747555536918) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981059645284720644) (lf 927840488345157684) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 846777897163571364) (lf 837768493180338228) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 140752723673156) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 1153043561538371622) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 138550008840236) (lf 6375596055) (lf 6375596055)) (node (lf 1135011022429913260) (lf 1026933972255146062) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338129) (lf 8191029986742780477454) (lf 6510338129) (lf 6510338129)) (node (lf 3473723) (lf 120958627741752) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 16912449632) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1022425976996937748) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 999920073488187412) (lf 2072813) (lf 2072813))) (node (node (lf 43433863667727) (lf 917511) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719405) (lf 94565516918828) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 124806381764656) (lf 62127843434513) (lf 62127843434513)) (node (lf 2089211) (lf 120956614475802) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 1135009369605242938) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 1144013269855240244) (lf 3825655833) (lf 3825655833)) (node (lf 12691760790363645214744) (lf 124809469722718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 990895283926171696) (lf 3162391) (lf 3162391))) (node (node (lf 122606218043535) (lf 102266661453876) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576082975) (lf 1144031961552781398) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 792711605111881742) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 891816085681651772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335879) (lf 126452897726469) (lf 335879) (lf 335879)) (node (lf 12550774955) (lf 86867861422110) (lf 12550774955) (lf 12550774955)) (node (lf 5302214723) (lf 124804636934166) (lf 5302214723) (lf 5302214723)) (node (lf 17114718415) (lf 6494001593950499291158) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 963857190736281630) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 7516635182) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 855787289937690684) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529118) (lf 828752496758816804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 466969) (lf 1135033558861054054) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 1144039658134208566) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244372) (lf 6936768482219049484300) (lf 16913244372) (lf 16913244372)) (node (lf 3178789) (lf 990900781484392496) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 786486) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 138546787516512) (lf 4094107697) (lf 4094107697)) (node (lf 1071983720075411622) (lf 8191210130727875624974) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490135) (lf 120959030394942) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 12080701492) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 963857187716382750) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906611341) (lf 1022420480512458788) (lf 15906611341) (lf 15906611341)) (node (lf 679987) (lf 8191183113528157863958) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1135001673023848492) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1135024762163740718) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 140752723607612) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 8191147093527231856678) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 126454441230366) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 33539064504365) (lf 1135009369001164858) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909873183) (lf 140746884251660) (lf 52232909873183) (lf 52232909873183)) (node (lf 3457327) (lf 140749300367408) (lf 3457327) (lf 3457327))) (node (node (lf 125906229436579) (lf 116562057658446) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 846753702403866636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 7010501419716539875348) (lf 909387) (lf 909387)) (node (lf 3473761) (lf 1153043563685855302) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 14362214486) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393167559) (lf 124809334865934) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 7010609506107596963860) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 1089632) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 810742497369554988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 1022418282294476848) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986667575) (lf 7231916395095520575514) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 102263507337270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 846777897163456660) (lf 927840485727911988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631447) (lf 124807858159686) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 7231952435987167510576) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 12482723886) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 1135020364117442638) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 7010456380421731205134) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 999920075904106552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 138553766936676) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022439171136667668) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 6493947550754970746902) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723245044590043142) (lf 16912449543) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703081) (lf 1026915280557473836) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226540187664) (lf 140754334122032) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 14020088513050675347516) (lf 120956614672410) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7895918115861830975622) (lf 116557158940756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1026922976333217846) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 124809468772446) (lf 14564384969) (lf 14564384969)) (node (lf 3293463) (lf 7231979457584931782704) (lf 3293463) (lf 3293463))) (node (node (lf 999886538786652302) (lf 12080332852) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 1144031961552912470) (lf 69823216672799) (lf 69823216672799)) (node (lf 129757741858980) (lf 1153018271159943182) (lf 129757741858980) (lf 129757741858980)) (node (lf 3408207) (lf 103361072988220) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335897) (lf 10603446279) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 7600869293167915466782) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 1022418280818081818) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992464) (lf 6936768487716607623190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1026907585519583262) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 1026922976333217838) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 891816086956720188) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 115457101795695841518534718) (lf 846766895268331556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393367) (lf 1144052852743716988) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276715) (lf 139646433361974) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 990888684440387596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 120958090870832) (lf 3309861) (lf 3309861))) (node (node (lf 12013854883) (lf 16912449590) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 1135032458745348196) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243881) (lf 1153040261392826382) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277145) (lf 8191327250706466537534) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 12482723845) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 86868935524382) (lf 103915460059277) (lf 103915460059277)) (node (lf 129757137682572) (lf 1022435873675477028) (lf 129757137682572) (lf 129757137682572)) (node (lf 2056371) (lf 1153024868766679062) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 113258623778862) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 138546787385390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 124807321092158) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3416479) (lf 828753596270444582) (lf 3416479) (lf 3416479))) (node (node (lf 86871821664394) (lf 11543101484) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107765) (lf 954876378217087054) (lf 8389107765) (lf 8389107765)) (node (lf 69825364353055) (lf 1153043559793541132) (lf 69825364353055) (lf 69825364353055)) (node (lf 3473717) (lf 846777891995222072) (lf 3473717) (lf 3473717))) (node (node (lf 6641602578041397330052) (lf 125358150811726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295802051) (lf 1022435872064864268) (lf 14295802051) (lf 14295802051)) (node (lf 1007659) (lf 738671709728833556) (lf 1007659) (lf 1007659)) (node (lf 3424613) (lf 122060555403344) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p36270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e682587a0a2ef092c15647e38fc6211c3f9859a900f201c41887c0a2eb14f4292517390462002390c04710661c8405d51718c8e1722387c82f0e1e01923a9c7cf03a21e7c3a944c1898245168a28064a29701948a581eaa2df1ffc418883ca2db057c041516b8a3214740e25169a2aa14e28b3c7d90e6f20cc39b48279076209c33c515383a2454c39d5165a2ca04443ed872d906a1cb28b2c4430a75458e8a8870c970f03c40984b839706156c2ae855f170d2e0e5c18b950ade2eda5c1c5710aea2e0a2bdcb890af62eba5c6cbb30ac62e325c0c5650ad22e0283cc6b720f1426e0b0813c8e33426c38c516185a60b5c58a515f8656212c3c2c8310f0945763488829906220a433c47dd905e1f728adc74b22b320cc390515783a245563ee9153905e1d3a8a8c8350e31453e38c88350e71453603281ed22971d6438651498a761c4603287110fbd45168a2870ea28f1f748a2c82f0f951d6e417875aa037406c1ef514382ce020a0c1c53d0aad06060c1802503014506810868b0bde1af289fc34d0f36154a89ec22f03d544ee31783810d8544e617482e721dd40ee35882d702de40ec2a6879b8f361e9c3f651378d6e194c37551358d660ed48885133849a09440f546dd8d62157c1d186dc8fab20c43ea50bb8f4e1e6a404c8231011180e30190bb0f2d42de35983b5216d44c615b82ae908b21143c886d98d5e1b643388348a25f412c41b51298d660e7485b505d8d660e840b791290696180482e512d8996156c2a5512b8d6605bc2b0854ea2530e8480f50cf8c52433a893c83b0fe91ef641b88470f791c0e2d08702a24b1a5432386d6a1c71fe487151238bb219823a1c8330e85448638880648f1f1fc43c7511f8996143a384c7090ecd447632086d6902f205c301511b8d5a1a5c36d46ff8dfe20e285cc6b1108a212438486ff106e1f9485c85ef0d8544662048478a20b44143ea5117908e1f8a871c6b10a9e15342fb90e2a22b1abc36e51138c9a1b723d1c83910761e8a888c6990db51fe6356884510921c2437f88370fca4442382c7050ff144462a7854d0bde19a435e510f81fe0512886c5310a1d43e631790f90dad134626884d30061442e35c83c30de10b268568770858f0b2403c82c6a21302d425551078c9e1abc34c83bd0db14416418884aa20711a42338030a2031de487fc6af0d2a191c36c45cd8b42173287ec5a90caa10ac2eb50fb88c2435287cc7790d8543de11d85be843b16a42d6821c90271c2440986028fd71c143f550f58aea1abc87986bd106e1c243f18845207943ce2ba84590c9a1abc33286690dae411c2a550f190761f92877c46508c600c2823d0470fc943b6016817ea1d71a1c04f83ef020e00c2874c38b0c720a5a873c2bd0cc14396862884aa1c719bc36b50e18b5616b401850df82f205ec01850dd8cc2436e41c883b1039436680c881aa1af18a440a86610ee2211c40d50d58c764222869c64121a31abc36c50cf857a198a866c5a70c6216fa865c1df04451de685688448e0f1c1c3bc50bf8d5e092c85f50c987ae0ca2863c775218b20c440350c3849e0ab240ac24b05720ab23bbc8150c051c0e20985cc8e03168431e86130db2212c42687010e06201c3bb85cd0562103405a84a6a18303ac16550bf875a0adc36f90a7055942f630187e92177208c40b50b98d62152c33486c0a16f0b5c1a442a18be2180433182a1092942d612782d706a142ce263850c8daf1abc36b50b1849e0aec15650af8fc642b64238836a1571abc36f90a7056142a64118776a14f1ddc411884ca14b01943c6871190321c42851c3e5085d4286020823b03ae080a84fc053047a086a059c03d050e02ca84ec72d213720d43a6509981fa03ec343509785c20d9284ac5130d0d424e08384e909b1424601f81630105173e2d485cf0c41423e0eb8200a11b01541f584610859422e11e823b052d422635c82570c41421e32a908588c21882841c053047e020a840c0f9023941fe07c8163023941f614382cca0f700f483650798d720f2283bc5a920eb1adc3435073851a4192838c31d068141be1878340a0db03e4189811ca0d74194834c63b052d419e1ab817ca0cb00f40594759906a1d62830c05320c1418e11d805303ae087a830c21f0036020a000c00f000e000403284150e161ece41987b28d8b1c2441b86c4a0bf1ab43c887990e121c1441b87eb0a9a153c33485ef0d89417633b8550a0b71ad431886cea0b31abc34c83bf0dbd415e82b86c5106e1c243c88825069217f433c50578bda17c433c834920ab20a44188794a0a703dc091505180ee151a827c40d209b131c298850ca097211c3c850498d5e0b5c34c8351205e1b6281cd0390b35411e37f8848a08b1094018502b8b3e1a44316902aa0870b8418e50418a62166a2dec5a70b7940fe39d882f0e4940f6357864d08b21b5c337854a8f4b1c1c3d2503b82de0d4281cd0190fe540de36185f1069140d60fe90338b4e10242e050318d1a18bc1c186bea0530d2c3359028a05f21243c9c83b0f2540b61698348a05707a42dd5029869a17c435f50278d5e1f8c3f287090dfe20dc42486bd0bd61b5a812c16f049e153433b8350a0471c8441987c6902b20ec40a50218d6213242a5501f8d6205bc1a6501d856e193c1d683df0db2406e3d09019908e211280bc705109d) (ReplayFast.packedGroup 6 0x4cc39b86fca23318cc88c51cf8c6e1b328e6c0970191472e29786aaa39318cc20485bca38f42bc35e51898c6e1b3a8bdc6370aaa1b328b8c555081545060ca8d98a27f11642a5513d81fe04f289dc24f06a144ce32b86e88f831f04896c7d50a19444e07480cca223092c3f844a78c26129a887c3e5086143e637b86fc8e031abc38050d7836605fa85fc04d239142d601a917aa1571acc89f42a18ca20a82849c6ad21f140961db9024a0af1ab482b50378d5a40da132c24d04c941be02791c6a0770ecc81d506d8d5a4502824c2b921ad40f632790aaa0531ab4814501d8d5e4072816c64f217d2e1e2ba903c908f0ed4824483b8d6640b241ac049170d20ce2d0917090631abc8c4482f807244ca416c6b1225920ae01c913c904b1ab489d482382be0d0240ac645102920861d890b490331abc88848178a26424a408c16320d9203e121906e900703ac83e434d8d660d322dac59f0b69043e01b810e8b9316842e441ed807207b20f7c03903dd07ae01c81ea87ef00ec1fb43f580760fd21fcc03b07f1029601a80a4814f00d405340a9806a02a2099c049026504c60248130826b012409a412f809204ba089c037022502e602380b8817b011c05e40bb808e02ea060c047018102fe02380be842b012c10a42178096085a109c04b0425045e01b811687f700ec1fd4115806e0452088c0370221105e02684168833013420c4415809a105220ec04d0839106e026841a8db71abc36d45cb8b42172a0eac83b03a91da641d87688ffb20ec3fe4713908e1c4a3fdc84710051e064238780802b206400a47af90321eba3aec8190eb91c7640c871c8f9b2064407472790321c9a3dcc8190f991ede40c87b88df720bc37d47ad905e1eb23b1c82f0ec51cee417873a8e5f20bc39747a7905e1eda3c4c7a70f111dbe3d3876e8faf1fec3eb47f19046205a3e8c82310411df6418877c8f6320c43e8479f8f3e1ec23f0c79f0fc11f3e3cf87ce8f771e7c3dd47ab8fe220423cec7f10f391dee3f8877a8ecb1fc43b2475f8fe21d7a37cc8350df11d8641a87aa8e8b20d43a246f790661bda3aac8330ec119e641686788e2b20ac33c4713904a19e20eac75503a9019638a80648e1b1c4c032470b8e1a019237ec70b00c9005637e80148df71bec00a46f98df200523f2c579077605bc1a586770d5e0d3430086710bf21b7c424883b0fca154a87bc6af22250d26359834886a31acc1a8434b8d660d2a1a7c6b3069d1af635686bc8d871ab436146df8d5e1b7a2a7c6b10a9d154e35885528a971ac42a5454d8d6215322a8c6b10aa116de2cf85b68b73167c2dc45bb8b3e16ea84dc0512135432e02990ca816703ac05950e98b4e43da851c0552145425e12b90e8a11f014488750818d72425a83fc23b211d41ee01f907ea0a700fc840503182c641ea10dc0530435087e029821e8447014c111443180aa10c221ac055086910be02a842e885b0154216443380aa10ca376c6b70dd91bae35b86ea8ddf1adc37746e98d6e1ba2378c6b70de10886029822084030104100436d8d720db2368c6b50da1078e2d681e287e316ac1f84123807e048a08fc03f023d047601f811c8197013c06540cf809e033a2ebc5a90bad407e01f9052827f014409f414180a205020a2c0510289050e0288142819b013c06640c7809e031a064c04f0191048601f8120827b014409e4125807e04922dfc5a70b7d17562d485d48ba716a42e945d18b5217420ffc04103fd081e020820684070104101420580820812205c04308150d9635c836486cf1ae41b343698d720da21b5c6b906d53f4635690308b83169c2e046d38d6a1b4a367c6b50d9d1b3635a86cc96df1ab45b74bcd8d5a2f326a9c0411fa10876029821c84cb0dec0b7905f203d098613282611aa51bde37b8014a393039421d84c0a38f031c04c91c58136188278ccf190cba3c4a8e1d1c305760af454c51c396160adc56351c1886216ac1f68686a37f1a1c08491b6a37b186412e825b0d0e46ee26a84d7006146e67e085991f8946de30c91b6a2cb055401d9164a36f185c05090e0a36b3bcc78d83251cbd405e7c083dd1e791f16357864d092a1b7c80b87c496df1ac43598b6ea367169c2df86a50486469a8d8c62d03d209aa5e6c6b10d5e2f328d7c3dd1f4d46b629e86a6a357133c27e51a98a8214a28d3c6a30d4a059c1a051a589da1a1a8d1c46109553f4603580210405375e6eb8fd909163f428d0c01d003e05fa8cfc97b039628da8cec5430d451b1635686c4a3371684325869d2335449e12790ad877242b241cd1271071466e10885caa15b193c3c8c6ad21591c263848790a333431c15651978d1218ac35fc6ad0d7d1dfe3bf876d90461db28cacee31c4a0bdc7c0519388b240828c8c03f0082410a8c7c69f20ad463612791288d831ab4360502d849e40b28c5c2770c41462626585710a9942b635f8845a15a21123e1c8230f85461e2b886d68d8b1b143c8518590861e941ef51018d5a440435f516589ba45928c1c5150d0d20060f488008ed707a43b548018c5a167c348837d05a20cc42db82fd1002208c3bf47ff849a0dcc894476b8d22167c31682b704960df42db826b0ffe20c43b55177856e45da8c0c2d106620ca28bfd0a90f2d415682a86788ee3211c3b8517d844e326a8b1d16300c945ee03291630151)) (q (ReplayFast.packedGroup 6 0x20ac2ad856315cd20ae578855d15c9203e78b82bd05820afc15d9223101e07348d7823f04863c644159015a00a197480a482b8096165c8038ee903a626b401c85dd0bb24532407cf17057a0aec374860f2266488c0e581cd07b646bc40793592009203e28186b70b2e16547e08ffd02ce203c774822106823c4c17683110606074c343882b1c66145c3ab8e8d0e6e20d29acc4b5134146be1ee8f9b0b2e46ba9abc5d907ed3c5e89992231e2d1c860458720a6ab03fc84d535383da07ac2ec8331042d4d46279934fa132047a982c62726093c5e78b934d9eea4d262cb8f649e2f073c0e681cb058e097c9a682cb010201f41128245048208f478b85971f36401c7748f1307b200e40258fc1050e4d246bb80cb0052021421780a51fe61c6c7d3c43f0e1d3c5e12f81cf039a40147d38f1709720f6402590b51f960a1c6bf534d80f601dc07580e9269240146bf8de5096a4d2e043931d01754d2628185970b2a35dc6ee90031ffa021c052871b0e2e1cec8ac80bb09223fcc217851d005a3a3441a93151c654d1e313868d06fe1afa9a2c60b0c3e0a5a9a1c6390da54d06118803900920534890533f89d21a1a99ec10501220d6c0c2533b820a1a1a99cc0f102214cde0ed8202a66b0c3408e53338476086a998c4f5023d4cbe087800d01494cb628e8140a65718cc2df53298a06151a993c0f9023d4c960798110a63b4c740525323813a05fa990c75f0e654c7e04380bb014e4c768a88722a63718d4310827d0b7d4c6608792d102614c5e8a880a6a62b13cc08f531381ea05dc098873b0e8d4c4604780e701911b6680c904b0db14c3e359930d0fe21e5c42686d8a61b19b433a930ba1a24c268178348a08b46ec872852502764112983c24104054c1686e86bca59f440c967530384860802938c55f24e12c6e0c9814b25ee03d4392873b02611306223859901c61302550cb1b06e62a82980c37d06e22aba97fc4d90d0d3eee7e185971f754bf62f590d0a5f7415441d46718ce20d2297cc0f5025d4bde04580ba9bf300dc01d80391bf14bd62238d28a0f3346c64b85c71a6541be074907920dd4bce3af870c8bd31c343d585e8a5e31a7482b42658ac209927b3cf670b323d7a872d1bb0a4d20ce34a90ff21ca20ca977c24f055d443e226910ea5db074c0f552eb85060802974c2f918fa31fc63c859922c94b9e62082f919054b961b8837d13094b8e07482c4953b0e041ba837f15394b8617092df879a0d9a96ec62f0d854b6e35c82e106d6186434352d982ca049296bc25706d14b5626384e2a5a7043c968c72d0e714b3e32a8620a59b02440bf52cb812e05fa964c64f0dbd4b1e3be82fea58b0e2417086cf0c1a0daa95bc3a7256d4b0e1199120a5831a2c8ea52bf86d2185437552bd8e3a1cc295dc2d306e20d2a95cc077059514de8908536a56f04b434f92ac8a6f1f7c29b52b58c720e2c36752b384120ac2958c0ff027d4abe0c68dd8a55b0cc4168832a816f0eac12580b6a05305bc1d0837520514aae1e286eaa553072c5eb52a78c721b3a952c52f0d450d463f687eb2176213c1a8529f8d264a7c59352a38caa10ac2e852a183d21a442db529f8d1e2cb21a8c3bb222a1b6c2fc867106a14a761bc883aa537193c88a52998c9e02d415752978d161b0294ac5f10d7d4a4e0b7834ea52307a417e4abf8c5618bc55f528f89921532946c1fd06394a2e17091bd21014a2612082caa50f0d6c3435285839628d2941c6bd0ef21b6a940c29d08e6170293fd1bd06d5489632a9224a4fb17ec2a5525f85ae497a5ddc69d0d3e2eea93dc15d027949e60fe85bea4ef08441565275a1ca466a939c5a10d3a20a2938c7f90db544463289110a4df09741b4526d87660b5c0b783510c0244aa935c1fd0b8149a634686c0816f02dc32882aea4cf1c4c41b52658ce61fc2931c70f0e4949861088f10a21b131c886525f85a22c6292ec61f0535496e16b834aa4b3417c1a5525782c2050a92ac4610b19494e11f8220a4a318143754a6794ce072c5a850eb8dc643ac844524f856e0f7a926c4cf09f5492e1708318a4930d5c0c05247851e1882922c1fd248718d42e052418c66102a91fc5ef0d7948f61c486d2a4770dcc126834ca473095c1b2523785c21a1a8a2d145097d48d63f5884f0db548ce42486ff0d7948c631586890d7948be12b9080a45b096c915c25d09a148a60499064a44f07cc14b521989924862912c42b0949488e32986e8a44318bc1c086bea04f409c2a585ef0bee1af43bc86d6a43f1a4c41452198d1641b4813854b10924862882d1050a1d48763d387caa43740642a592198bee1b5a90bc02705d5485631886cd0d4613c42de52138fd61532907c5d10baa1814874920f043548463bc86bea41f075c2df520d87ca10b2905c6bf225e0d2a904d2070d451c563eb8714a40f194c22785d0a40b133c27c520383163a1a900c8410d7947fe0b18340a3fb43c42a551fb87ea1e7c03251f9909243c48c951f7889e1a8a203c633080e16f28fac827109147ce3f58714a3e318c42de51ef812e031a8f6c0ff23d7057c09e51e98c2a0da28f3c24506811d9638687650425479628687d50fcd478e116870ea3c3058c08e51df812e033a8eed0990239476e8d78f74a3b307f418b51d7a15e1afa8eac62f0d7d41b687886ff20d9474e37c8722a3a3) (q (ReplayFast.packedGroup 6 0x1c4a9d1d38d1362189c4d3937d134a132c8e589a90ab61af4857854aa73b0dbc08689b3271a26c431389a726fa269426586b123961ae435f883d106e445c4d4855b0a9615342fd8169273a20a416786870c324e8c1b6538d934e4df44d284cb0d6204344d991cb0d7226a42ad93a7273a4ad44bf82c7057a32ec65c8687059e0b8441387131052266c40e87670fce0df479e8353271a18f437553a7821a1bcc4d9537d821a26cc9be858727414e9625a84590c86189c35e883f106e1f0c88b8495031a153a9bec10d1366269c9be93a387864e864b181cb13514df68e586f10dda4df432b86f3134226a44d884590aba12d431386bd107e21043e187050926166c206852f0a494e7e015821aa73b1a7c4ce539b881a12929ccc15f02854df631e86f0a6f701dc09e51878856149254ac697230d04364d4937d0c824dec36b884d0eda1f4442490f10dfe2a544d8938d10961abc8e5886b10de1ae431b93971346269c264854b0a9a17ec0b48829059e0d9c1cd810d0a6249fc4d2538d86de0e2c1c4897f13360af43148663096a268431b8461271a09ac1398601014611fc2aa89a72042268a9cbc5550da5421e2d49086a72b42ec42890d0a1f30ea486842ef8bb218fc873410d909e1c14424879321e2212c3d886af1352472c4368869272e166c9ca81cb039a073c25c90f9134e0ce41ec84c92242152c271854d0e92180422f810d05de0d240ba5397a6f626a29cac84921e2212c3d889a9239621b443481cd134e13242a584e30a9a17ec22f845d01e6043c414872b133a0b6437b50f9909e1c1442490f110961ec442687d10c821abc4d491cb10da21a44d3855f09924e542cd854b09c607340e784b90bde17ec22f845d021a198441482bf05aa43e29cac8510f4a213c382884921e2212c3d886af0abe13242cd854b09c619742fd83df05e220a29c9c2c7057a3cf29c8d0d10bf20d229c7c2bd04d5439e31490e6868f17f41a38826a71b07940f485bf13554e2e8f086a6a397472c4d4530f8c820e8c98753838746093498551cba39626c434586892706268a9c3d13f0fd6210436151cb8c6e472a93cc1cb12c5472e93c89b30de6472c90ac80f135d472e93c89b30de61b34367899d239626843348559134e11642a587ed217648544cd8389071a4e1c4cf5215a4f226cc37986930d22268c90a89aaa39749e44d986f30cae44cc2c485830dd615644b189a50736269c09691cb0f2a1f9c2aa926d1346267c34983891335472e33586650cd21e143ea832b0a1e0cbc8e55179a2f20f7a9c4c2bd07bd4e1e3ff897ea70b0e8c9bfc24d069149e693c88490cca26bc320937ea4f349e49c289a2a4f31a2c34789b1135618dc4d392790b794b16126897ea4f31a3c4d584010d1626c431b869313361da43c990f10cd619a42af854b0a9a18042f785f708be05a49c4927920b64b141b79386a4f305a434589b10c6e1a4c4cd868f13561b54332886b10de1b2436b89af109a1f4493c897f057a198c25d85bf03ca07dc135826d06e6029c4cf871705c20dac3a1825d006203bc0ba818925c14e2633586d306de0e249c3c99f07460d229c2c6ff0f264e244d885550c6e1b4c1b7866b270e267c1d18349049a25fc1c69384a7132a544d753878aaa18dc3698389270b266c3489383a39226aa9c0c3a913394dfe36b937b8abe269a915c68526b648ac1b550358c7640d29bcd37f10994dce1709043062e058c08f4add8ffa2072565d01921a12a56565862721ca2a5456e526b853e0a6c0f9825900612a5656586270d861af4344868d24d62a542049372952b2b7c1bd8a94a4d7266c9358409135549ae31d926b13552b2e313937926f61af4344868d23922b2a9bfc7d10cc14dee313937b0d854df634c899ca6f70dbc1708381133a25fc34c83a904ae0dac0b49271134d4de631390e513454dde34683790d7d4dd686c86d6a6e7266c4d59245133e0dec4bf4add95ba4dc61ba86c2a6df18d493c528b8d724a2a872c68b0d79426e081909a826f00ac012813721c94db61548212a6d70bdc0f5536982be4d9e0a08103820604043435365811e039c0635363882a4d863dd872889071814309847c88f7120c305847aa6bf11dc23786208ea7038c3a984bca6bb0b8c1a0535b85ce096c1b553598c6a16fa9a9c0e30e9e1f2c0e884bd031212149885085881618cc84251af8e6e04bc0c480c6a02b00d406f86fca01b036c01a804901e23fbe385872d02213e6e306861f08fd2d0e1898120895b1eec3a044a7894e12b23bdc6530de10b0e386877b058520ae1d6839f074a2d0a407c82b101e3c4e80a8f749dd31664806480f901e35fe040807b0595203e415880f244644cc2198ff7039e40142cc84b9201a404480a8f75058e4ae412f854709b613c48d78fef1afe0f8c05483f50f3e1c7a415c80f1dd20aec899882a9dd34d6425a935d26b21214407922308664d6425a84851eca3fcc0e784911bba03a406582cb058e4d6c0428225048208f4122825f1aee02948038ee91e263e6c9a9871aa6b34d642cb935aa6bb01ec04082cb1ec94d6e7b291af81d646ba9acc1cf26b24d2295cc07d25714d669ac81cb0b2e35dc98f8ddca6a71d6c3b181d326a54d6607491af8596091435246ab8596091435551a3848a0b2a78cc65723453c5e302861308fd2b9e3cf87349057) (ReplayFast.packedGroup 6 0x513ca10828318054b9e9738cf2a883341ca1589c0a87f0cf4189829721820a729ecd3d9146150d606a8b1aa86331ac2cc8c68a85f28e45188a3327b220ca9bcc61928d542fe683937919a51f8e26487e299df019c1654cd1850616a42d68c73048a087c6684c73a88231cc66182f9185d3346141944104be33448d18c2e99a351048a682f918b231cc07986a125d1327ea14942f193e50fc17a8cef19c9327e3078617094a326c64f8cd3199a332c668865d0b2e42faa17c151021e1cc4a189121283f035460d4c878d060bb418c832f0d42516464d945d22fa507c6438cab18ca324407080f3009650ba643d45d2866507c6438c6b18b6317426e804b01c250d2643c0f307b6321c658804b282a073ca17546b853a512414d53e58d020fcc26e84fd27c951a62799442a8cf1ecc20b4b218b8e2c82a32c2f502a6043aa31c14928c303c409754398fa21fa28bed4391a2a11046944c7198e245f4641545f85f24bb28a6d43319e631dc6198cdd191a3394638943902a216cc02581d301c64532a2ec15902a230eaa2dc6190b5216b4a115459a86616a42d68cf31946330c6318c3319ba08dc070824327b60544079844505da043c39891210096087c6465457811e031aa2ac3d919a5514e020803d0539511630c86830b4e16b414d829727aa5112a28c3d919e5513e06d944d81120292a25d44b19860f6c64f544b87b20f7465154498b4e16b4983544788a245c2a22c3190405510e0ae80f7023d5106a208c3305e630a2a20c2f505ee31daa1fcc8d05ea30aaa1ecce50b3233a2638c233045a31c2a1dc03b007231e2a1cc449088a34328a5c1d3229550d6a1a870aa86f036c0718bfca65f1cb499754358e5a045aa19c037007630d2a0bc0e9059533be2d48cf3194633bc670865d282d50c60718151006e1cc48908449284150663078617094a506461f542f806e4484398810ea85b0c4c9ed542b9a52166469954298096509e0238c0ca84b023c0655423a116087a9fac65d27e9326ea118cb70452326aa11c237045a321aa10ccb707b633ca9fbc44f27ed507e1ed8c2c9a6334c469185951a4d34c62cc85971a61507661d85991871506e39e8130a17f122401b85a9282e321c0a890bea83316a46208c39185a30ac32e8c37282f12242e38b9aa82b03cc8b24cb39a4a197465954138296054462993cb1875459e09891670a6950463ef853aa81f414c03493d4a79705749e5540d81b602240c580a50e331c640e853798b4e16a44e389c51386272c1ee83d30c7e43fc3129378a7b7169c2d693daa817317c62c82f7184d50260a58130a80f0f1c0de5405809a0124627540387ba32aa217c025023902ae01e8681085e14b4028813b010602ac870442f8c1e185c2d485ab00aa10bc0419401818612aa9ffc1cb12f134d668b84dd1a694ff62ad91f7899615326a0c5a70b5645ec2054c018b4e16ac278840a8b3b0e342ce8c010d92169c2d686a327a6073c0e68d41010210dc8fb8451040637e46a18d211a2e321402683e3046616cc38593fb8ec20fda6a0c6a327f634849fb8d410b2e34aa9fdc6a5234e16a411f82451a8632746958cbb0b8e197452153f98f561c329fbc5a90b56146421853f5854a0b0a9f9c79306914fc6439887701054fbe435886f01054fb669a85991a554fa60d98180a7ab00fc9ea4c018c721b342ce838d180234e468393e90d424f9a9f5c16302494f962d385a927ca28429f4c6a927c2333c96c8281187a0bdc6404c01839a073c0e585a90b564f9c35085430a7a15149f08ccf1a7210c414382810472341c68e8c0119020cc417b804d087e00d461e9121023a1cf407780f7025e31529f3cd2d0b3234929f2ca0f0bb22832683c5a70b52271c4e285d913852cf64248793069516762ce8b3d0d92341a9f1ccd307ba32da9f0cccf07ba32ca9ecca330bb228d2683cd3927b2341c51a53d98b4e28c2683c5a90bb228ca59ecb3d27b2341a9efc21113ad341e1d18d06a7bb0e2c1e353db8486080a2bdc6d5170615ea66accd507ba32ea59ec38b27b2341c1d48b3ca7b30e2c9ebc6d5078d16761c589eb071a0dbc307859d0b4e16a45198a31138228e434886f30dd61ba41cd8559144a4f5c95d87990fd61534264917b14154f5e1cd82d30d6605bc4b9858713ae26a450c869d1076132c82a53d581f2024487053d389e64b62612c7ed21760d2a611c04918463662388c7110a69308e6128c23009a376c35186a50a3a4da29e8c1df05d54f3e85093bf279b18d42de532d82c24cb29e5c0f702394f261f2840aa78f148434353c58e9a1cb408753c3847e087a9e0c0f702ba05029dfc1d703fd4ef60759064a7770b9c12d8364a77318ec14e53b781d611f29dac4cb0aa54ece34c90d0a763090c10353af8e4e1d229d6c3890d9d4df62678686821b04344d7527989964eaa086c9a726fa49e408689b30cae26842ae89a8a6fb49e42ac810d1366442c4b18561135149e64d4937d098a04344d991cb24f2268432184b5275a26c437992b512fe18a415e8663103a43c489f53ad8c4e4eae35e93a9a15e44fa93cc9a9021a26cc93c93a78cae162488553a38fa2439a3f1c7e3227d4e7637f9346a71b488486d90e6a6fb4e344d8862726fa26944d3939d274617ec4d484cb0d62472c2ad86bd106e445c2a6816925b6266c4ce82d10d3e)))) (q (q (ReplayFast.packedGroup 6 0x1c3c7f78f330f9614c425e54ed8f760192a75cf2d06463c6aa56c0e30b321c42652d09d1e6603646d94715885a10c432a821b0ba504ce79d8f330892038c0998f31089e14bca738e07006e534401694ed085a121438a8e5f01fe058474d8019295a36cc02394c924c64bda38ac0e31e6200dca6880ef005a329465080490dfa44847f787370e62043c34994eb1e7242746d994c9026204bc263869f0a1a0b4438a54eb81c653aaa76c0e30a3a146472f8f3929d7165ca7554ad81c6381c01b94d1093e030c79c859729d6397c28e94ad10be53a2a75c049032e53a6890875103a104ce799804d29a23cec21f94e71c0e00dc07191210e623e9c38d813302ce3c6ca748f2f01c6539c70380ef0056043c17682f71d9207fc12f80a91aae11cc79b54e99c0e00dc0268f3b087e5344a7380e30e161d84a7441339c0e00dc0268f3b087e5344a7380e30e161d84099801908a23cbca74c3e307ee0134a688f3b087e539c703803701c6448439880ef005616bc2d98ec904060bb4087413380f604caa72c18b03a104ce6518ca729ca0134a688f3b087e539c703803701c6448439886fd0e6e53a40998e9aa9d3062c992883529b3136c9944133820a041c7038f3b087e038c09981270056328c65394d920e20c141a04133806e53440778132a9cf381c0a494caa9cb040c72f54e389e23cdaa70c4dd08e63cbaa6fce9b29bb041c08294dc853f038c7994295852a183414f54cba996397aa6ecca3194e1a1aa6dce9b2677041c99d54d9843646d2a6bc4ad0831535681f812ea9a7328c65380fd0d0d534601594d0a8db1064a3683f8a9a3089479d822d04363bcaa66d4cd1e694f169e281d0a99f07fc9e68202a99b1a8479e54cb9946329c08154c98326063472f80ff1d35531e1118ef2a98b11442a354c381be029aa60c089014d52fe2c1946aa9571f2c3e487a722a252aca5ec43b082951860a5818b22a604c23c7c78f0e7d35960a48d6528c152ee04380d3017552e6081813ea96f113c21654b581fe0502a59c50b082952c607b932ca95b06240c88197295952be07b8140a95b397ca3c8e9a8ddf195c37754ab801e029aa54c09120d5529e07c92e69f4f01347d354a585c2425200cc019003e020aa51c1db05d5005e00b801d01050c161828686a94310ec24484bca91706b4a45532fa2a24cbaa4fc07700f20c0c1a041338092052437e8fef0e6e136c9948132a93b040ca11549b904e20142e65499809a0f8c8fd5497860a080aa4ac121060e1a1aa49c1972811524632a85d2a91f0c448f0532582a24c92a46c10703090256188907a8127024c04a8620a917146ca3c5489891a066c05d5487855202e29dfc23b277d521624580baa907067c97b4fef806e3fbaa40c9ed13860de451f547f87c6171c20b547d835e47baa3dc289058d4cc607c9330a8f30584958547792d625c42ba897ca8eb039c832547388720f8c20a83f528db1d843da546b8cae1bc2a2bc4a708c21294a2b8f16a8ab0dc41cf883a8db30e8c12686d8a88f160c89954418d320ea4198901b21a150fe1c69342893312642508620a85f06b4958427381e60bdc087426984d217c4139515583a2455429a542382c2146c09f53158072053c024844b25854ba60a580f50316454c09752e782ca4c5284ec49f0859414603d90509adf089c0e981ee9acf133c29e84fc9acb4b4408840058f6e4484002841499a302640654c9f83a242740884c87889a127c906479d811602e2399c97d12d20ee44b1459d8b3a0f641e98d6e8b3b35941e88d66870b331c1e98cd881571aec31c859d0da61b3c0558555287e1bcc6438c9f01de1a8466893db067e0bb412185ad0b52087c07f801f0d02169c2d5825f0f3a45c42268529070a1ccc51993d9143241e48a6c50918ad1e7630c94530c2e097c23e80b10106114c20687338b4e16a41c28a3913ae0ea4a174385a8ba34c4a0e943d021e1ccc3ce838507a20d0c9f48d0299a31864341829d063a11cca2085a70b524b9c9ec941d25d250f264fc6190d0616a42d6831926f211cc0fc942318e61a0c18c825f229a341ca2a4c8781de009430786170d02186434185a70b5a0424668829b052e11cca2d943328d6321c101808100fa0894354917d0a8e04ec28e851b094a50640678c9ea843036c0544cd199a21a8434185a70b52097ca2382ed063a0a0ca10945d2862507408787310e3a513c5fe859917fd511e122882299a31a0c18c937908e602c466890bea87f18e42ce86d30aaa1b3c2d385ab287e1a84a23868327a60c5c30b946c998f0f641e88cc6a87f1864354943f27d5340e681859919fd51b623e81f98506512a055c6390b3a1b4c2aa947328da18e42ce86d30d9e1bcca39946f03f2186434185a70b560c6435080ab22e211cc03d9470a8df1864a2985a726f2354c05790e0815702ac30c94730c2e1aa4121946b28ea0a6aa10d3d918de5084620546b848616b42d4821f28d64f6a055d4730c32514c30786170d06169c2d49477053602bc870818502fe01b4035804f00aa01a46a98365036612a418c839b01561a84a375477a8e6185c1209475a76e0b2aa39c61928a60a5c14e80af21c233be0358ceea8e30b2c14d546f9a62286451989fd082650baa36c123023e0c4c0b286a8a8d70a0c6435459812e4382a10c15104be03cc08787310e3a) (ReplayFast.packedGroup 6 0x555e9cc814302ba0c62aaac6992032412c86885f92251554e31586890b6d536e32294daaaa300c4aa7c0552a6555361f69532aa9707cc0f15549aa724d6a8ccc21123324dfaaa3c64106fa0af4a20554586fa0adcaa1c24b23615506198839d1ef154fe1ba824f232e44bc894553d86ea1afc41b904b07461a6489485f92421548641b85f92a4142ae2bc816f222a1b6c2fc85f70cde42aa891c2bb224554ee31d93b9260e0a6aa9cc027005605faa9bc38304960ae47e8952da3621dbe3b78842a4234844868529da6ee44bc94e537f8bb2466a1bbc2d306ee4dfaa4dc5a129354f9629793e4a59f16a496750458b0a411293fc6b924fd535630d952ca467189c91952818c664a02a4cc19929a9327e0a88c9e8267037c099414d88725262089c14d022552560b19494aa6b16a434354458c0e5112002c04d0009516e303945aa70f15749c355258b524da298dc5a7263513060ac84c0a37b1ae48de51c180aa4702812c6b3204942de34c90b6a9cb0dc4a9254dd8c4e5372a6dc62729b5534e0cf94d28db30dcc36c54a58d72529258dc0f51635518607a9460834703640d1546f8296539293dc63b28dd04de0388136a01b052c80645ff81ee49ea1a3c5ff068d4e962b593a4a61b17cc98650498c8a4122a97c2d72a5d54ce32985d0a76719049d9427382a609ca652c0d91949521606c9484a9130364a44547f888a51faa2fc22728bd504e0ac9412a81b052ca064385865e0e12a98c15102214c7e069931ea6d708c49b5529f89b64a7a0eac5a503a9545e0759516a9970e24a654ca388ca328aa4bc243292d4cc60b29330a5db089c97653798c0e4de25a1c16316854bae12092ea957f189c55f4835829220d2a3ac23d043d20863598820902f0fa440b4811807e2042401c2451005267e086899ea84b023ca3a4c23808e308a9e4c44d27914e5e07394249803114460053958c6e4e5a906c44d2419428e22690a2a0ff010483f50b7876a4e5485b552f849a0ed41a4552da676027c0c3552b86e20aeca9255298326065c6e3552786fe0aec8c29346a46748cc9d954f785ca53daa92c39f22f25152a91d0bb10861b02a90d04b0691547e1c686ceaa3b15d42a7551ba08e1b7aa8cc5eb0be24c2a8a1c2452285545e1208283059954569ad821aaa27209c3c18328aa23058c9a7550fa656102aa86c08100fe086c0158140aa1716f41005509845a16cca83c1d303d9334607480cb19a24712295c5850a5502f600780bcaa0b06c48e655038c1612aaa80c03b0f5a1c3c00583f4a9ff03ac6d954fd81d247ba811d023097953ee0c6879ca9f3181430a8296813b027c04e8620a9ef0b8c01854f58e9a0742a71c5190b194cce0eb9332a46f1ae491b54e185c60b9488154dd857a488486dd0db0cc5536e15d8660a9ab035439283ad017d534ea4180f529a9534632282aea99b18c436954cba10252ae30686d2a673214488a525b90921e4c92d480d901a11e2920c1f503c53cc6920847e8b7720fc8b985ba9e5f16ac2d3840a9b6702448324d65876a275a653c62726ed328e05782590141211e1278846901b18ec832847a8f5707a4764478f81e23592386c44107c61224a59429f82924ce2099d4a1091252aa02ed4cb1946329c02e81492132381a089c33b0f1e04ba02ed4d30a0604cc0408db31e6a00b479d811329e608ec764805d0b5e16cc79794e308150176a698503299a3cec0898133005a0204a79823b053e0174a6e8e9b1d9210c42e18f1b29a2328c65385e5101a1cb484c82731c0d0a7e6518ca729b604cc04094d30a063cec6d98f3500fa0a7c2228f2f29c6151a14fc133005a0204a698503022653cc11d8ec9007210c42e18f3b009253446518ca722421c3439887ab0bca16bc2d98f2f08164264a7041139e76533478d94d30a0604cc040807d1b663cd40778ca3194e3cc421f94f504763b2484c8e0705ee151c26d81130e620a7c9a054f59e62175479d8ef30b8e533409391b513b553366d994cca9e710b4a488430a9bf021ca794db3a9be534c2838f390a123cc401681330102140c2168f33088e42746d98485053e012409394d101de067c97b87250e761c3c09780391d92090c11d91b4a06718cc81954f381a6029aa78c27d0c4152f61f194bca9cf1224a5e54d3a9be534c79954e19c0e136c99254d38092052c077818b28121cf439c915129a2038c79b94c91e5e11cca608d56a99300ec22091209637022c06a814b03162c6c989855d28c11c6638c80a6a95b113c0414ca581165212099c13301f6534a38fc089006a038c0a58049262d068e0d1948482670a7c6528f3b02663cd4a738e0701de3ccc2cc871f22ca3cba38fc59901fe3a6c22594d101de1c7c7f78c9f009a011c0c88f311b663ce42918c868e3f166401b94d1004a1c7c03d844d1e623e9c3a781d1031253240638db28e3f3cdc2cc80ff1d36112c01b94d1005a53846ab8089014e1c6c38f91511f4e1f3c3a68f31097a07442428191085a148c79c5317a62e1c2a652cf3b02663cd422594e71c0e53440778e5f0092329479784dd053e3fba652ce5f00923cec0998f350896539c703803729a23294a7894ad1e6553c62258ca500923cdc225803729a253846ab8f3301b61664a77d1210fbe14e2652c049006e5344077802d0a06141c2848f391e6211342168ca5090a)) (q (ReplayFast.packedGroup 6 0x2722989c19f262559fe25a8662acfb190432f52838abe4a0a8b3c14f22cd59ee0258049065959e63dd8416823713e427d8405023559de359864f049e1fc28c3c585230d595e16b86b30abe1324b2b566da5462f8a986d66d0aea4c3208dc11b010559d61f984feaa3f18e4a8f50ab88961c3a3f2c7e5205e42aab39c12d1c9144d62af9134ace310ac296566f8ad212d42cd566d8c9a15d436f553d85ae0ed4a9e427584ea0a1431048478c9e211a389c5a505b21c4ab20d1bb21de5904018566baa3248422f6c4c90bd959a612582b904d94bf6170927e959704040a246c58d8a0d222f6d2fd0bda17cc56586bca5830b5c96052cb83624b2ab33c6270d79499e2cf92672461599621283f0acc719043268b90acc3014402781bca58f4b1c41e565f849a42dab2ec2110f2a1e14194565b82be0502b2cc6412465595e89a9627109617cc41452c1849a0dec960912f06914eb61c490810c1a4eb297ec6ad104e20a4424883d25f9595632796539062411c54a528b87124a2ab28c6411529593e04e8184ac4f1ac436b884b2c4e2122985c3b90c9e093c985564d86a22a12b25c8290fce152aae6c4592b99592637586ed0cae1632896d12d1095591e0f2826cac8b185414d5643907a1ec427152fda5fa1af2b20d2a12c7f10041f846478c8e1732856c37b049a18bc856563d8ae229e291fd0f10dfe48fc2a851c7a38e464a960c37b2581548e1bc9522ac7718943f856398122061ab1bc1db0d0d58d64f5963386ea28dab18c6d90ecd3e167918f84ac5f0c2434347778f26579c3bb527784960adc93b47a38f46580aaacc15d2ab158b61d69622975f39840c98db4962f58b44c740b7856e02da1a8c16f0af20d442a64afd8afa2eba55cca9315720adc57e4abb95762c5c1bf8b72ac23584451b562d870228dab15c2110b9958a62ba9192ac4f20a493ed0f124f917f635785fcaa7b5464a9e560b8d661e4cb0556258ae2486291ac571246a20c2b11c64f21a14e46320862724212b2e56588369c0348c45184dfd9c021b246fe501d86fa4072986d047227d19e63ca930c8bfb17f433c882921764c3642593908bfb17f498642b3816a0aca5cacb950afe15e45c44b95978a15dc5ca5621838a070404b80caaa47548c41d4abb86ea0dc45954a9f953e2cac1be8aba953f0dfc1c08a9eac3f3f147da84dd1c49587631783812421586e7d183dd1ee1586611e82c4ac2f161c3765615858e3dc2b09c79528a958461bf89c0abd357a41b6560f86ba1882b06c24f2a4644a2b05d5e7104d58262c3910aac0f0e841a656058f364a3ab01c381249d2a4e15e82bb152558060de86e5037d4b4e078814925a557fe2c4946aabfb0274acf47818f021e82afdc38b247157e61b9898eabef564424055f5896a3d02ab9c2bb2ae557ce2c4877aabe30aec32286628b83010c02085c0abdf15748c955998c5e488415b824b2b3220fa927c3a5249d3aa61ee8ea8abdb0dfc4e5518f86ea1ab41ce82d7231d57ae82595e6abd3095c1cc55e78bfa19d41a455e58dee1c5aaf1c36d06d20b841cc55e1874a267aaddd5bb1e49577e319847cabbb16cc1fb55db88921c3aaecc4490979575e2ec869d0b91575602580470561574e8438a46aba30cc41ef55cfa25e4882ae6c6510fe14296852833aab6b4bdc0ab95b4ab97079413555c9a096445c1ba905cab8f014c02a85d6ab8b187c14c55c385761914ad8818d25dd497e92f9272ab831d140ba55bf874a2d3aadec3a5102956ee1e98f44902b084440a5389a4421e8c9c455b98176456c0e847198112036c38c55b781e6043a969d2d3025d4f16079815127894ace329877b0ba60e6c959538987024e22adac44924c556ce2248752a0ab1acc16b87ff0d3e4152ad8c39f049e0d32ad7d31f04dd56b62d086490fe156ae20085bcab5302440c255a7881611eaad2c025023d568e3e594a0ab43038ca30559fa6760612accc76d04dd45e61b9917906ed55061b89540a18f42a4acc88148b970ab486385caab3b049c296559ba1520ab4accc2090ba5565e12782bb22f20d22aa5c2e32a95565632985d2ab271c3c9a9554b84aa552aac8c60b0c3e0a72ac7c041007a0a52ac6c74f03a1562e25584550fe156261b9899694df00a4537558788c211fa537c02d030d2956537837314a954a65ae82bb15b139f61ec8d8faa5239f40cd8d8eaa53065c0c98dcc9cef54a473b819b1b1956160b19326ab07095c170838706d548be1c3922eab03066c6c5557f88da11d4310557d8b421a741089512aaf73de41ed8f1caaf30cbc35455778c0a184c23c557588a2102aa55d4ab06d555ce3228660a1db00a48764b0d93960df44cc4ac980ca1f3c25e4a9b961a2a6c564412182ca0482950c055085200c23d5c37d0f552b7631285d905de2b7495047fb8ff6206a586c2bd056e2c32791c3d31e45027e04f809108fd55c699d817eaadf0fbc3434f2387aa3c8a2a8c4c90aa155b6028804f03890fbe1f784d895370aec54d556b8c5209baab4c6b10992209a11fc07d047e047c18d556787524eca8feca95099615c48fe8848aacb439cab1c813103555861b98988aabf0b84aaf80f920864c0c18c555f85c24dcc100807d0486047c18c555d813e05faaadc24f05ae08443c3c329055a42a43c3522784aa489a8ccc64b05764662aacc0f7027d) (q (ReplayFast.packedGroup 6 0x2c12bbac5a71a86345c6428cbb0b662f8415d8b04a1bf05e40bd90e099635dd46584adb83660daa52dcadb074e296a48ac6190d0616b42d5891315b624541ce8ae321be0db2bc5c99906e627d200bc01720c95d962d385ad2ec95e2637f91969a6b4544a104c439a6a310abc3cc0318ae50346374c5f98ba0f7462f578583263022162c07300de0b12bc1c3f309f95e0660883d918295dfe14c8394ab330e04acc577d8b5216ac28e8430aef713d4bb75185a30a465abbcc99903d22902bbbc0c509555a262d385a9148e176452045b5ad1216d2bbacc2d09ba32aabb9c6170c0e11e2bb8c63f0d124c12bb7c4511e5d5db632e8cbaaed71bd4352576981ee46dabb3c5a70b5a0a04bb2c241040132ce6598d38aec732042d98d10a2cf2fe463280db02a2459abb0c00d2a61516607f9458aebf189c87a48338bb220cabaed0030b2e4042af4d5e906cd540e3029502aeb70adc15e890eaeb3032c0de52c7a58e1afababc53d0d455d561888340aea737742488ff29fef40147fb848b1bc912be32b8461095d5d4689289eeae9f212437f9230ae9b17644f7574b889e1292adcc44f265a1474016842ca95b52b42b28571178552b65da855f176144c61259130a9431a641d49180a3a7474c05d46478d2a084488383bd109a212c40487852942191a405c0872b7120161ed83d51f611e2602a94ac8e0f194416b839d0d3e0844381880510161e4c3838789231a432686490c2ae9311841ff9664a6ab06ac9aa574782be50bab3cc3a306ed02f6032870f0f761c9405e8416856359e403242ab856217e4155574585a21a4cba1c3312a255cd632597348f23193c3c846798efa19e2ba0c6970afa1b7ab9fc66b0d7d1c0e34d8702ace3131c34b85fcacbb1a74b2e521f8992487a2ebc5a908561954b3886870bae040c9e843d787ae0ab2159c2b3095d5cf623480c5095d58ee2cf963aae770e7c7a555658c525592b4bc6292d2e4e3aaf5c6b30d7e20fc41b95eb2e0519d633986670cda19d482b5709849e5c22984c3a30f231e44b9d866b26115cee86886650f215ce61da93b2ae6f189c35f46718fd6213c3f690bb074619c2b9ac3b1231a08448bf82acae670b9c12d836cae6339fc0c98dce8e071924381572f8d8e16faa93c4cb0ae21a5c813551d88b25472946c3a52a4d47661c3958305c24a348ec90352b0959ae0488030aa4319dc337866906ea0e8ca8c966b2a421afab96d68f13e95cae020803f06352e365c18b8cae530c5ca88831c949f0af4527423f847608fab93c5971fa94cae329932b0ba544be8979690a0d3095c1c39068ae4b012c8a5572382de4a4c33b854cabef18ecafb57198cee154ab7cc59f2e310b2632296f9008e0b22b90c61f08f15c7e7a885b31da158660749618ae3b1034a99571b877a596256ac3a9075a2b52b75c0e101b609ba90dd1172435411eaf790472dd55c663169110ae2f0ebc1d4896687830f041de8966ae2b109425257138c7611e29d1d3a310995c467f181991bc15c3e1d48818a5370eb494d570d8ef24452b85c62b21c94b5629892d4ae130edc1a657078aee5c02b82c3b9222919c688a86db0bf219c2b81c24f2b995c068eb9192ab3b131cace56ff8aea43daacec53109bd5286196840d2b394876a5e921d2941595e34c9656ac4b1a5cb1250418c824452164c24f06ea0aec8cb82c9055d20e625a90e510724102b7ec2d724e55a4e2ec9692adf714c47b556f98576191435686250b3e0dd41cf824f232e20fc41b884321521f443f8904b0f4a430c97795f12ae656c41ef822d01b2121c2f092f702ae498ab7bc4b52be15bd621385d0ade71a64a9e47a38f464882812d11720964092b78c62721c95bbe026804b0c8d5bb6212852cadd719342ba86d6aa3715c4a8d8830adbf1164b6f53f9907e1f44a6d45e7a7f2179ab74c6f3288d5b9e32b84a4adcb19042be86970dad5b8e25296e1889e10c2900c53d0b19438e95e829e8ff31fe48719271222a1fac33285eb24015b7e32691fcadbb1624b6dc6f322655b662c49132adaf1594b6ac69722395b4e25a86270b3620e435e56d18abe4862b67c2d10d26209ab66c55708f15b2e15d824b2ad543e634c90f8ad933c5c2788482ad8f0dbc9ca56c5899e14f429356c38662549ab60c6690d795afe379880ea297089c8a556bd810e02e2b5dc28729fd5ae6081813cad6f1144021804f01d2450ab5acf6b1c2a13747a856b387164d0a7c5c3d51f155ac607582ccad5f00543a48174ad5b132c2b7913eaaa7554c8b79230a2cf458ca274003a2ce000c38856ab86e62662b54c0f11fdd4a561ba9294ab9f573c3ff56a78996463ab52d0cd277e174a94ac7930dfe4a5489447e587761f92aeec4452bb956ae31995aaab130dd4ac441a38116068a09bc069026d191e34a8646a92f076ca4b50eb8d7243aa380c6950e015a8e0a88feead43588407481c4acbb0b5cb2e918c8c07093c301918ca58b093c962569f84aa4ee2b4ec3c50dd94cae999932a83bb0774111569ba1e220b2b4cc6310b815a5e3848348ad2b44bc8c6465f8c8612d432f56938c7e197a989c08b26254c660789318ad23093c1a4568dad1a2adab47c37514995a36a8f8b28974b2e8c2af8ba4ad172f5c2af8bc8ad1345bc35e5687a1e627dab42c37113750bf61b882fcad07095410d568186e2) (ReplayFast.packedGroup 6 0x348464889150eb21cb4085868319ba0c7417c945f04be4ef40488c6501e6043c0a48823189910460798410966f24543ac8d211922296c396804f166e31e40a88b5b007a023c87080ef102233745afc2f9021d2d6e30b860708f92cde0278245122a45442d385ad00824f6c10092eb05da097c5fc932f289a052463294591899296e68685a70b5a039406c80df1956305c5fc881125d6296c66e8c7904be517a48acd21006e32440258b37189a052448a917d0e16038c6864b5781d2468a59cc65d1a292cde6488b39195608a402580371a2a2cdc0a880e10e152ce668b82451922012c01b8b391a2a1a841168d0f02aa1c2c06882ca922b08b468a47658a0616a42d585070a16343cb708d0a8eab012c116870a842730d45718c910d0616a419782130f16084463c831b05ee2712109c157122a084c8be822b0096169c2d6875525d651245fc82ed006a42923aac04b18f250ec0e98764842745f4109803f0456012c30b86190b4e16b41928321189a33ec02880f70bfe43840c481b50356028460b8c6525d6055c3aa879d2876498a3aac0d501b6305c5fc81b5011e03440634213865e1e2c1098325189a30d463c81d302a650cc115804b122a2ce437e8755042a34542e38d0b16ae113c3544b578b5216ac218977d0a06148c6878d130b2a53ba59ccd15166f10dcbcb843f163b5df4685478b8d065d9c18c9448842730d40a9822b18f2074c17b82130eaa1e2c19d491581c224546554b0d850e0b1a52dc08f277924561ec80d501b6337460b8bf91023023c059441182a2043a10bcc1701a6028c02381890022245458681ab0366313468980f1029630d420887250ec6085c52d8c908823021ca448d0c842f00d43ad82171022332210bc73b0d0619ec2d4822b064a085c3878135086e140c20891c11a152c360778c6501e603d461a8c4d007e01448db4811812a3374408907b18f20bb413392ec94b7348457194031991245660b8cfb122a021c069818914b61c943b180110b5216b41118c91161a313407a80f1064e319461a82130456089c664881118f12c3660b8cfb122a03bc0518051161a31948db80f3007e30d2586c05119f6183c0d686f101722c341d488fa961b437c1d18ad387522b4a48ac5a90b5a0aa448a4a5b8b5216b4a438915844632421c2ccc7070a330a226c18b031a301a05cc44d01720e9405c839b122a296a226d7910dea2c3405c844d19a60f3cbc78d42961b16a45ad85a7161a2d5a05cc0b913c12c362ec8b5e817302e4bc84ae38b5216b4a3a40b981721bd2568c6892b9d2b1601f85ad0b56025c07c803095470d5c1c942ef849a1b1205cc0b905de2b142268cd50d922a8a562c44d0d065d9c18d86a50d521b24bbd9772954711349f04801836a0422177c0ab100102e65628bd315c6336405c8ad116f602ac22686830b4e0bbc644831685df2c745518b310ffe1e5c59b87d105dd2b465628ae319b202e4055844d161a200205cc44d198602e4198844d15a22c36341861906d6330c58685a92e560c5c18c90df20c62f7205ccb7b17ca312c2268cc3161a169c2d485ad079206240d581b518c6512cbc0808b28ea035464680b90e4a1d6c6548b3116722c74a24868918ee573c9764ca98d06169c2d6972b062e0c64975976897cb2dec2268cc30c321a0c2d386070b5216b41928c8d043e418c845831718ee33cc5518b3116722c742d895ce96f711341988cc2961b01440298cb695c72b8c5bd80ab16192deeaf68a4c95c723243418ac50c322b8c1b58b7b0d765cb25bdc6830c322b14571836b089a0c5c5f28b7b01563226bb2944a95c72b8c5f2d6ab01565a3a571c44d0d065cac30c8ae306ca437c1e64bdd8bfe32da5e9c5a9148d2b162d485ad044632241e38c8f04222f4c5f280ab158a0adc1638ca897a716a42d6822319120f1c64785a704222f74a9f8bd2991316a483c85a90b5a088c2268c8906621a0c30c917106d60dbc2d38a471482272c32583870712266452691772f121dca8b8c5a90b5a088c22691711912323c1ab83d9191945c62d490798422291a6a0d3d500ce36ca65bcc4b064a32325e9c9ef04222b8a1d8c69d0c960ec4aad4b05897a451c29d4abd80fe02041a0444d960a2af42268d40957b5e4c0558b051a42169c2d48d4100f6020422882cd148e5e7c83c859917a62af45ec85d9057a32da6a0d79301563504400c9e10b4e5a244cc89cb100229026a0cb051e5e5e4c2d385ab272a45c46a0868106221a8427d579faf323462bcec48521455e6e37a8d3aa5eb4bd422584491a454bd697a8d32af3334a42e38c9489fb13f46a145bb8c561a242dd9230af2f11142258d0eaeab058cbaa4d218b5216b49e14c9d8b6631fc26e8c2889fb32742e38d2089f31a0427e84f906225e563648398960b16b42d38b050486080405597938dea5e466a19689ad12292aa0acc6f282a3102582ca4b2d122c12bc7ccf30d9234e2bbcc6c90de9320e35084f8960b2c1468a978f19061a042d38a152f221bd405586c92ef213fc18889caaf232c1468a978f142a4e5437a578f9906186434185a70b5a136cbc78cf30dea02acbbc96ab139627d4aaf836aaf1f136cbc68c4109ba1a84699578d86224faabbac4dd188132166a18d170b663212582d7750b5216b4122821f0b4e350c68b8c85193a16cc5ee8b570422))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c05340118c0e004410bc61708fd07ae5f7942d17e9046e28185090a0a314469381b72ab10046008811981c63492008cd390b4e0024340801109f64f24a2e92f527ce34b461e8d1d006e013408c8c6d14b614a459b811a8233169c0048681002213ec9e48d1d1a5a3494a2e811925ea4f9c0f582170a06141469b821f183e06dc0a1421f831a313210bc00927ce4bd4008945d1a4a169c34084fb2792347410b85391a59085e3ec87dd22b24d4c6488c1e8237169c2d48a1d0236286a0f5cc55166e518208dc5db29dd004608c860f0c2e046c0f5932714b64f5426d8055042e12a40088c2117f22f4c49c401180aa296c64492f527ce00443e787e10a76348c60e8d1b091612f2008c6170c1e01542548053008a296c64492f527ce16a40088c9b00ca215442c8857181e5e7a008ca5b1912169c2d692eb0021046e08c86a9285a046c09293cb09b6504c97a93e71951046e34186190d520c441b586070da60bb4a1692f50b5216b408d8c6b18b2318c0ac8039067a087c62d804b22960e041b989f282371aa4a1693e70b4e16a49ec811a8ecb01443b2411b80124bd402185ad0b5634cc08d815900a203dc63d8031011e308208dc0090b52315c60b94610a06443a08cc00900861a0403f807d00d201dc797811b09f60464655d1e10d5132a669c80119a5a32040088c549927111c25e91470a6932460c68ca4991305640a58c52981f1974607848b1959320e026804b192531ee02380090b5206340e8874b0ea2456497b848521460874890803918fa329463d421d844a08746384c7981c6507a632c5a90b5a1c2c6389475289531362458752989700dc01c8c28986b183c30b9397018e06ec2524c1798de34a462b95a117f334cc8a68d1e97cb088c1234bdda2861a925e9cd290916347a5c0c14926312dee0a496a8966f34b42848c54963b0dec35f47c78dca1642390c0d9016a183c30b85a92146443c24284ab097a148c3e3844d0e412b166a1976d1a5529e6021860f0c2e1a0434185a70b520154851910f279246dc25584f70a4604222bdcb810af516d6344862b0b69296e02880ff1671250669086a889f3140c2c644358d92155a161c1310e821f8429c42178d02014402a852880234c54a0840099a2e002421a80110c2e181c3728cfb058634442ab847d07a20f4c1ea8cdd199232ac14384f8801310d400486f31a2d00260048c35042e34423b2c0f721c11306ad29064886b345c37a82c381560b0c1638caa8587002461a868107b60f7466e8cc90d92320cbc6421789e6155a109c4f32f1900460088d1083d7013c56240119a26343416180e3002231940f58c4d0eca51820f5cd13002231940c882c3001230d407b81eb25ce343a0f5cd0d01c605648ab821280230b0c6868d13001230d401f80f9294e343c0ac81eb04261f648ac873700220144a2c90e1182e0214a4440119a2600440048c3501f21a046268527042e5022161cd0d0b2e344a10bc94114f22ce4562821717f1084e6868d13001230d422385390eca07ac07b8c4c83d7344c0048c35007e183c30b85a90b56140c3b28505189a342c0289559086a5ddc8704011801230d401f81970336313460b805128b1002600482c31992042c11a823119561e2c63c40099a1a0b0c66481530012313407881eb17f2084c087873100221d7452d4213858633242d385ad05da0bdc17a8c7919ba0a3410241eb8012313407880491a1a0b0c66481530b4e16b406f8011021e0bb417b8c79040a45f412f90b4802301241618cc902a600dc398917d2241002668682c31992054c085803700a22c7459b878d0e62038c0048c17008e1c2c3ac84c118f20bdc139810f18ca03bc00881eb16722fe41318cab04260cea59cc5ad0b5600f4b3544c19a1a038c01b8b1d058633240a98009182e011c3859151166e1cc4028810b0b4e16b42d580410f1632ac26082ed021e03bc00680f3006231940488bf9014a097c83f8d151922197415289ae89830b0c085878b1956011c6648153006e169c2d690a1040a324468a825f27e9002668680e3166e1cc458e8051058633240a980370b4e16b42608cab001231e4020945918ca03cc08782ed05ea42841028cdd1922345412f828d0eaa2fe48a8891480132cdc39884c1195634340718b1d00a20b0c6648153006e0bdc139810f18ca002400894590e1600f43ac8bf904c607aa260c051058633240a9810b0f1631e417b8273021e319407784c128b12cde686875d166e296e0728a5b19562b8c6484b37806e343458e82c31992054c890804b19220b0c66485a7166e428463c82f710e92cde08586830b52418c18d4b1d886e111c21d8b1d1a1d245604480dd014920062428414898301c40d4813c858724543ac810b006e1a0434185ad0b563484648804b14b62cdc655822902a20f5467d82c3054a305c02784c1167200f4073808f006220040634b39898234846488b37195608a4025917d006e2fe45bd916689832cdc6558d21192200dc02589150eb2296c11481511a1a0f5467d82c3054a305c59c81af23be12142608d0f0d42345a161cd0d167245f438787250c2e181c16183db04be2dec68b8cdd17f2509460b94fb18ca0d5c23c86c907292dee2d385ad04be098c9818c78966f2cdc60b8b7b17f224548a894de96f70914075907d0b5a169c9758c79048a) (ReplayFast.packedGroup 6 0x5dec2d48c9125ee5e7461b41178b5a169c975800900025dec0068c2918720014b5d8c4b08a2010c3408683009e023c57196b721c230ac61781090096089c0ab977d186e10ecac9400d800a5aec075800900025dbc26d84512ef6010c30786170d021a0c006804f011e43840778109193e0584bbe81890192129428d8142801b0014b5d80eb0b5a169c975800900025dbc26d8451008600348a18117043e106c62285ad0b4e4bac00480012ef603ac021845122860014b5d940b18d21a0c18d860f0c2e16a40b0977d010612a411e8c5b18ce31bc2458b20883703cc0c68c9e843f054400480012ede136c2288c111812306c6058c0704625df460c804d0876216208bc00900025dbc26d8127022d00360a8800900025dbc26d805100aa02a4006811781e2327c2269784801b313c6038c450876087a002c0eb0b5a169c9758009000211440218005001a5adc8a186170c1e01542548053008a014463c815100120004bbd8683063a30042d48d1d022e31f46728c1b18a20be40c993191236104c48b411780120004bb784db180210ec6408c551932089c5bd400d800a054400480012ef616b42d392eb18965dbc26d8c0118e6045c398800d039e02a42cb8c81199e34dc11893f71a3a0134202c43b224102a600480011802349202fc43f2241003600680e30021003600480012ede136c00281510b5a169c975977b18e6045c396872f0b5251d40068011999a0f64672400d801a0024000977b189611243aa8c6526a6509a006d45119a5001600480012ef6300461e40018d5200040028d33045a348464b400580021aa40088001000a08b400686a9128232542cc80a900be016c11285a70b5a30ac64d8bf118e2311c9ed820105da097c997940d0e9a316c0e88193032a30340508c8e8153017c02d82250b4e16b46908c2b17e231c49ed820105da097c64d932f0e9a07446908c712ece32341e88c8f0312089430c86830b5216b4a3a882323da31c4187836b07890016006800100be016c11286a925ea18642d386070b5a50ac620800527b60804176830f04be33cc49c8c0305364cbc3a687db03a206241e88d0501524e6428185388153315cbc3819318420286074947c802300142d385ad25d6348464d400d80021aa4a1680059a4231c2000c6a90012004497a80011a46001427b847302c62ffc9938c6b0e3e510c6294005800202a468d86a90142003400480111a46038c69992f528ba30ec01b8fa70e161d3c38d87cb0e5a11cc25e8bff090a001208dc18923d502a600680090022000469180e30d520cbc97a85a70b52428c9e4848509ee11cca2e84bd02361f2c450870e801b0004004801125ea169c2d48d3112722ffc006910f2792148c26d84f718a64034a0e400d8d520cbc49c811b00022ffc0048d2301c64bd4050800d1e5e02a4635871f2982314c38d870f28865172006c0090022136c27b945d283a1c2c8a880a7001a3fba054c00900224bd4000893917fe1aa4197811b01424fb469180e30b4e16b403f8081080a4c9ca2e941d0e16454439680a70152003412f810f04020bb463f82672f2a50f2000c0090022106c00086a925ea2154050871102b2130c01b870b00ca454439687bb0012004442a85991a3234c40ac80430d0211cc5fe853b014e537c006800f183654c40279459036214c429488010b19130e00085990d52002400892f510aa02840ac832f283a13dc239816310ae046c5fe81eb8e164544a60407b83124e62000c0090022106c008800925ea1aa43888855000202840ac832f0a0a1f7c08d81eb0e1601948a887cf298201ec61b8c6709ee561203dca7909ee058c7978857264e01ec04084c30cba0b2c62e4a79890a30e461384c30916122432e8c05187e30b4074950483d702840ac832f023601943e781ea8fbf11cc00445058022002497a86a90e22215400084850142056401b870b00ca1c3c8a8872d0f9e1d3c002847303d72ff45fd84c3091619745f58b5717e5001600880092842074405394df04be0624042800d2a62043c26d82ed06fa3cbc03d86a301925e5460a40018142056419780090086001426d8f2f00da11cca1b811b0e1601948a887cf097a34645fe94c118d2029ca6f800118361424a2c8c50823700dc01c803503d62fb2050cd21190500160ac80050fbe2c1428181590012010c30b86191a32013428285091a4e31440af942f18d2216461c84730eca046c05047df8012106e2399436800b056429a87d90f66001407180e11a3232bc20d8ae32f31001629a87df1926001468c4855801200442d385a92146443c9e484850a06136c2398855286e29e242ac0110012169c23993c909ee34c42cc941d10aa2ff253cc1590a6a324c3f08bfd006a2284032471182b200242d385a91a5250ac07187112146443c9e484850a06136c6494711801234a4071942b02b24bd468f804d1272300c01a870b00ca1c3c8a887cf0e9e07440c487111e5e01ec05394df097a0214610848501911c460ac8009002250ac49c8c031a52038c97a8d1f009a00d4387874f03a20624385872d0d52136c27b87111882140c5fc953102be03bc09f4939801211cc008485981e63fba42bcc39264e31a242ac0090b4e16a488793c90a46136c8068c508a7700240088d3101b6028c2d494310a763464851849f14f114ee04480351f4e)) (q (ReplayFast.packedGroup 6 0xe3a439c24f2e691f3e34892908ebb1c443798073234d1d5e127824d11d1046608c8f7f05f23872388c5ed11891c0e10887028dbb116485e95ee8bdb01bc03982cb0bda00f402089270c720a6430f803d008618dc23e45ed8e220d0c47c86dd05760eb403780730596249cb4c864f0bda1b540208043078e3b2c79f875d10361f3c479893d0ead1f3e31285b32ae51d7638888f90c9e406436c8b368e2323e436e82bb075a01bc03982cb124e193c2f686d50082010c38887cf12021d7447683c7123e3b2c79f91070b664e8a388c8f90dba0aec03780730596249c32780410e22563c84b836f121a21ca388c86500de01cc03880750e220df49f847118dba23e415d806f00e60b2c02087111d9224640f48b049233249c36e96990bda2464aa387568e23249cb4c8873114e1b7447c82bb00de01cc16589270082010c3b581e9120a5c7a36ec06f00e60b2c493969911f2193c357803d0082010c4a686dd12661f3c84b891d11ea0df4125862d0ed607a4bad971f1d921c4436486c708aa120236ec8f90c9e24fc48e9455217621444a286dd129124fe49388f90c9e240447a8929127b0dccb2f492f8c4a0eb4327912321b243fa493c5ed117924868b481d0921b510448f48f991f224342f68911121e190448088e9124e0e2449049278bda244447c890111d2243c320890d007e0104821892191f6597c47e490180de01cc1c68900921b01bc01f804100e60dbc82188fd06e623a4480c2cb2b1d23e648788f90bda2444b4c890d00de010403982cb120223a40f4837d057a3b4476489058d923b32480c06f00e60b2c2f689110c8200f40208639212e563c14c88fd06de092485b88fa82330bcc08c48eb8c7600f402080431123564423e45ed91d6241449785ed112223f447d83b52cb1224644888eb920a24bc4848901124e2484475492f8d161a2429d893c924f17b448082b90496189c320803d008624841d692210702440441f89270906566a490d71b0bd924062f68909120a190448088fb11d21a2c34c83a92c392426037803d008201cc31d825705960a62448c9050bda2244497891f0d165c6a448c3b9120a22442f686410d1648cc43c479187721e42482c943106e4064482893f121524164908943106e40642f689051212157c88e4921928620dc80c85ed2dae441c490803f0086359a4a1c041246240cc453493fa20e248a482c03f00861a5c6b389048bdb2fcc5f585ed007e0104021893f123a23d4819863b129a18ac5fc8bf50d2e359c4a14bf9921e0ef44944bf58d1a243c327929d242224cc1b7825728a51e46127879097e72fac037807311ea0b2c2f6893f008240cc4a686890b82243c01e829520d20dbc893893297d717b401f804117e624fc4879033129a1a24856893320860b841b7972b056e0eb45f54bf38bda010449f890f123a092c819837f1fa20adca96894c8bdb17b44944899842252822f6cbf311320ea434c868b00e201bc03980750bda0b449f84bf397e6220434c868b007e0104821836f0d8220dc80c962d121d2fce3458b5e97e344743bc966697df183423e4bed8a7625322f2d6ef0bc92fae197918496f70ea415e901b2acd2d7e34c83752a792d5e80d9114966f23d4ab388ea964319043304b0580e201bc039807527e12b8e32090e694f30104021924292833f448b7902a92732124498c6ff104924960248b7a923706140de491780924742311c59f22b91706311862b0c4e17044a648cb89964e1a42ec81310b9215e31386c290ab44ac300972290a71a1427f483986ea5a02409c1cb113d2046612854c8067214c313803311960af49c790e72dd65374ab582330892029c38d81cd0e1d20063458627238d1d9631387648fbf18ec14c47cf871246423b2c56310711d764989699126d1d5e492969912591ca6315862f11e50bbe31782ee8e43021c069931d2d791c462cf88130ece46c229dc6330b8114161f18065029a1eec26d93290829130e9b58273a64209ca25ec6b50d720e4a226c4eb0d0d087eb6889e8842f09e491441ed8d32273208cc2f71c45016eab9899e80b302ac2ab4005800a50da008d4d71069001607180010b5a00142d392eb18fa00442d98d288023038c2d680050b4e4bac63e8c7915c63254027803d011e4384077881119ca01640088cff00b61d5c3ae8731023231443b28b5f1871046602c80d1064e46ba02dc1d300b607b412f93bc80230014008824501c616b42d392eb18fa31e45718c9503a6013c01e808f21c203bc02c805b01a21a04341811925c651f40638c3518a2042412f8189037642440f68d27089e1d5c69187370a0e04c2008c0e3000a31e44088010823306d4063400987c61052002c0e101c632ba000c0050012000460093e10d4234ea08bd1510e5a5d8405340a983264c7a002c009000230040028607042d003606d9325257a5302002c00900023004bbd8c3d001a0014b5d800900025dbc26d8c01022e02a42cb8c1f18da34dc99293f70e5634748ac8c90822f054400296bb01d60024000976f09b63004228977b00861a04341804f011e2b8c87080ef02120584bbe80831906347411281171fde10ec21f8d28822f073c006c0090002300408c80052d760024000977b001a30e46138117180a063410f872922b21f3c3a581d100c212f4390848b186d087e0c680090002) (q (ReplayFast.packedGroup 6 0x1b043359036983b0e7cacb46d98db21d9c4864c1b87524c3260bc57d025a441460b4c19a132048260bc57d20b1305636190af2d59245601a80392cd1068607a81a102e91f06153892c81bb037411491631229192634d84130c9215bc22c84cb0f82124a00dc01b21bd1e2600d87889823006cb204c0f80364bf2606c01b2515302e00d92a09813006caa84c0780365382602c01b29ed300e00d926a9803006c9164bff803648aa5fec01b259d2fe600d904497eb006c93f4bf3803646ea5f6c01b21d52fae00d91bc97bb006c8df4b43803646da59bc01b22712c7600d9102960b006c87744d18036134253cc01b21c1295600d90828063006c01840838036020a528c6b903012526327894884c735c41318ee292bf1a04b3a8000904f167c34882d1104d17e62f885f92e1a1af24aec199228125662ad927885930e7c1644405809a10124abc6b1243d045e06d811692a705949a74951993a00024a6c0392e49252e345970692931a5ca8d49478d625c0a4a2c68b238d250e3459700923f1a2448f491d8c4a247248cc919000121e6bbd8878927f18bc58e493b88c2500249bc68b247d043e0a4810e926703cca32400988720022037c44f00dd24b606a94fa92531354b32492789aa5d221dbc3b72b85248e04e90d6923f1ab4933491d8c7e448a48cc10b27c9244e797908485fb0b4c17e49118d1a548a487c6b12b992436314938e92170e948cc490987525552480c61729a9053601d814c91ff157c81348fda912165c8ad8880821f03c4087403faa021c6c0538007001e00fa20ac28329fd10160718404834f069c0a480f10a161054a0d48fb94aa0dd41c08a5091f323e47f381991bc923e60ce819b1bb123de1e98f8091eb1bfc3c982d326ee17c41a448f387165332478c637210d23be0c68d9491c7133c47148eb899e14f427d48e98c0a182c25448e586c205f2471c05500a214f429448dda6ca12a246cc16526a1235607f937b23dd234613d828f119d130e0e984c2919f128c24d8620827f06e409f48cd872a0e641ad831a918b022c06a81910e561cb48ac87430e9a4bdc0bb855d110122f628d9256916b142ca30444d82ca11349a748ad88a24f241f2851d0c6643a4a7941eb806a07aa44fc18b0261106e06a841a8f6f0dfc1c08980882b1c9c3db80bb001e1052444c3e308720fe2440c19b03a121e627a816508a2151c84c949516861354a87486b899e45d2403c8070925219606d94c090bb11042248fea854b0a9c1528f0c902736ec6d882a31ba91dae314824b057209aa3abc029005a0612394c3dd1f151c4631d8259015e0a622f6c097030917060af96b88aa300e4961453b85ca0c72272c14f02611386272866909c10b162f786c2817f445c825905c80eb006c5ee4073803601448b6407181b2122c05f406f8a3a4cb4016843080870c8ca3140418d16475c2a8403f807611048fd40338c0a185414e401b90d600cc00d8043007e01bc15d804112524914a9f894c80df0e7c0198375049e170403786c2807f00fc440406f803620dc421904b0f4a0d241ef82cf065e5caa01fc5ed007e2312020d75b115a23d201fc01b007e0104821838700de01c4bad88e880e301bc00d803f0082410c1c382bb056e23d2037c85d00de01d49d3801b078600fc020904300e60e1c162807127de21e4444889f116a00f61d295f480671c4445e401b8e22006c039803d0ed600cc4ac853b12a217644798956806700cc582853b0eae1ca440988f511d223bc9a3883f0fa25bdc4784813960a1a340198813121e23fc32194dd096a242a409c53b160a204c322868d00665374a9b893b096a251a409c7570a7601bc03982cb160a1c44020894d2eb60e643d5476b960a204c432875711ea1dac5f6486590262c1438888650eae23dc3b5853b12a11d5e037807305961c44484875690cb4fe49a3481380662c143888911121e23fc3468643271a23a4484839311d51f7e15c9542806700cc01ec5ed12ba1c444af8913160a4d1c41f87d129b617b44ae871112260aec03780730596010402186f52e3e14ec4a94033806600f446681cb121500ce01982bb102500f640980330e2200f415d8910807b16244098033056a195c582803d0082189c88586f10736234415d88fd115a0dfc9a38837209644a412487de9027243c409839b2bfe0eac47148138e2225644878033160a5d6c47a8a79129a18ac94e8933274e204c4714033960a1c44038806f00e60b2c019891112b221941a0892d06620e9478e83c32a5624da432c0330e2223940e5894a80672c141bf88650c4e4d1c42187a500660f7c19888d1119e072c49148d18cae162488588fb253a247a019c8650cae0e6c37894bf2bfe1564019890b07562372019cb05268e20dc8259117107e1f443b6837f0d1a072c46688d511b21914a2a84cb11a220b42a689090c0202340194865960a0dfc48788f929ca219449983ab274e238a47ccb05066224a2432d18517d91d760c98e608eaf0e4cac7471180de01cc165875d2eb61c443ab803d0082099e79e8d6304ce3b423aec757007a010414a88648e231bcc38847578eae1d741c48880914f0e74b2e475780e201bc039807527de1d741c6871111f21d5cb4c839f114d22b6bad82bb11d1229e43588a710f222b48cc88b491f3006c03988f384365652476c6cd0c72) (ReplayFast.packedGroup 6 0xb8c58281fd14821894184805b0d661a0c33f89b3049e242c6668a470caa421c2e8827504fa109c60144e18c8a558caf84403849a0dcc3ff8709121902362f9962680b70b8420189f3139a3fac3428683059e19fc4f58db10de627d44f886991e22213442587d10f0a023402d86a9065e0c1419490cd041227b431285d913de174c32a899f2dee278a02dc2e11fd62734788884921e221343e8840313e62b8c4c2838d272a27a44f2855f0992152c2f7805a811b0b847f589cd13d6100c4f98db10de627d4788884921e2212c3c287b1109a1db44f886410d3221fc44182cf0a5e16c44f289e90abe13240e5928f0a96589c046860108ba1a3c4f690cd23e24dbc0f283f3130a243427083d901e60ca4b57820d133d16c66d8852f05c227ac20189f30de627d44f8853d13ce27a42b284db05c23fac4e68f1110961f5442687d10c821a64357840313e60b3c265911f272a47241858309071a27b44c2859f0c5a0af457188290cc6178c2f085b1097624946fe4db185c2100c4f9917b1b620b844f4840313e627946f286a7060646226f2c9eb1e1e15642978de513c657bc88b87f30b3612d44f84de59bca27aa6d8c2e113d2100c4f9951f130a27ac4e68feb13ea4014788855f1876062442687eb201a279426496290a96462430085ef0bee0dbc4cf82b71b614036170840322f627ca7fec3ff0061100e1708feb139a100c4fa8f1110921bfc7fe43d790961e1442690a907ae0ca27fec825246240ac4c24f118d32588c4cf440385c227ac20189e3133e27c431384b52be2207437f88252de248c44c289e5206a27b2787c80f13e1100e17089eb08063796b6c8ffc88070b844f882e10cae27347f58403130a209441f90a9133e431c40a89ee8807195c1708885180e19fc6f286890d1627b44f292450c6a100c12c8c049bcb0b8478786e5110a301c4e6899f0576191432b9667107e4dbc854880913da37944f7910925653c3e17089eb133e0b844f489cd1fd60b8c80686570ca6278c4f782230aba084478786e11e21403617089e9133e1bc42ac900d130a409c4f19037227e5ab433489e70b0e25a49d289f0a06f1fac420923120574dbc4f6502785c21bc42c49004a01b15644f4900d13c616247fe500d8c5e092c35684590ca240343f887e9107e44fc3349220a01b19cc33393aaa00b27ac7fec1cb12d13fae1708fa72bc227323dec4b50c86116424987bd2ccd3e9e1ce839f133919264e789d713ba274c4ea89db096a19227c5c3a1073a259a79fc30720f53c3626591e52d593ba61bd824d0c5e5cfc1a44ee3857a2a4276ec55f2e1e1a6441388489d8b488c9f491369c472c1486a46358b4e18d43104de58c7e1a742ec939b0b9136c63b690a91b4b09bc6d1d31f055d350e126837b216d34b693a9106882f0f8c3d387ad26ae105a695c43b29650b0e07a8447058534a611c803702a63e9a308c6110c3612a2691c6170c1e12a20d1c48b03464d8420b4d1f82b2455268ec0f12925346e0a581590a1d34666cd81931c7d345e34f89e09a2b14c4b6b85652071344e54b8aa7114e2b02688c68f0d26270a687d6a5241e16f432a920c99bb009c66e4d0d8316064c6d14d0ba382326c2184cff8c0e1b3267dca190ae22892672d73d006132be34c8982978b03a40414bb7864a534a57ed33b195d2a264b989eb02de28922b3c56715fa2a245db85731789337601282ea99b31954b524cd585a21a64b134cd38ac205bcb029292999b281432184b50aba57bc22c87e92c7656b43e18a41148e124c206920e99934f4c9c54cc78d1e595a661d039208132de0ed8204995f485c0c24b318d1e1a4c5984afd995e2bf453e4caf8af258f22bfd4770af215fc4fd4bb39dd24012540c68f0b6d0ef61de899e94f712d44dc4a779d4e3aec32e8ec48acf29dc2b685670ac22eca53bca771502156c53d4a778aca157c53b4cad8b2e16547fe4ca98b2e3a3264ec69906512e0e11c871e8af72e0c2bd4c9b805a00bc1754b8d9c92064c6d24b3f810201f42a3457b8af62e345e24adf967e084456f4c998b6611142f44c9785c20e24a554c958bde19a42a54c939dba3de417b8e1e8ff338e496c900a87770eec2b6816f0ff1323e171820099070b4c1b8834899031bcc8c44c7ba4b65ce263cc077068131c6174817906cd31be325962a98db43a410d4c6b87521a641ba82d712132424a8c8c69906e4dc2632c69305a659c2631c381049a4c2262ec2d30c4507fe18781fe98b709549204c5986224f2a62bc08902e90a5612282430529315618b82e304350b0e0a782c298a7037ca6048f586f223d22f9c5f70be6592a628c9ed06f628fa0cfc0f5033e05da626c5a70d0d312e61d855f2425311e0b284f52989311607a8507113d31061e381c0987f0ee496446df8d3230ec3f5855f0d5e13242a585f70bf61b7cb678848987b14642c54c3b909e30e62af9041222a20643278ad6986b093432082bd2c6255aa614c39f185130b6ae087229857093c1ba86450576566c3cb883f2d2219acb9b4c2986ea57aa1dbc39f06ea0eda33ad03f29750ede33a824f0d5a189c32282bb0d8620fc41b884321521f443f8904b0f4a534415695f12ae656c41db83df01b2121c11695b4984f443c2544c258bde152a48ac629122909a601a8039057a09a260fc3750746434442487930dfe)))) (q (q (ReplayFast.packedGroup 6 0x55c07181d107a6165c6ba86e51af5361e6c385d906fe2f526c3c37f17a135b6a2482412c6e533a6a8c053047a020a38ecd511ada1c7417983d31c3d35466f380e31aa235b670b83d11c31352e6a58e1d046637ca6a5c231047237fa054c4490966361c6f780a91a95354638e8d5107b237a26a8d3410f1a420c1ec8e028e3b0f646fa4333866612e422484b31aa20bdc6b68e790e3a37226a8cd511b5a395438ec19310150cce729805706661c7473c82331ca11c7614f87310e3a37242a88daa8e3b1c746b44333846208e41998e551d0e36b2729c9251ca60bdc73a4e53924a394a73ece7d1ced42b60c58d4ca12336fc0c98e6ea117062c7374e8783261e3a3aec75d1bb3362c81b81950dca36d2656c5970b323da24aec95d1bb2064c7434bb3995a2eca3d6c15f2eae05021fdd4c3007e1c6c2f187ad07f54016a85853a9e9b025c0d781869c2740143728d18950738347b18f4d1e422a0c7324e0b81c63d925e2c04f1789351675388651ac52a067068e131a8a38145408e0a9caf00dc22489250eaa395a6edc05301052a1e7b184451e992a0e11c8dda9503055c11c8445007d26ae4d58a81033206546c44a61864e1e3a529ca53150e29ac5418ad114c14216aff86f4a1070c9419d507da0fa401c21f8ff2a0fb112421d8ff8a0f336fc98f8d62a0c70904122831e8e3b1cc438e94dea0bb0cf4354504581b6038c6ad503f9e420f4c7a05039971e1c9281bc193032e36f27a4cf2907a63d226f6ce5d07a639826c1cded1b06065c6c24de782ae052c6f3502b9eda165c7af5027809e039c0414d19921634626dbc0d501c636da3aec1990eb9403670283d31c1140164d58d189fd75a747d2858c9817302c1f8461b8c12186c23f4fa58cae5b649554f11856a0f6c80b4ebb9d76062c7464f0f83263912781c0ed01053be6906842d07da13fa778c2bd13213b560cd81931d2537b60cd81931bd937ae0a581591bd537f61ed8fcc9bcb1adc9b3405f809a017a6edc44512490ece035820084cb0ecc1324db192be1bd4354854511d61adca5c4d9f8d52151429e81408f5f148c0a243f58aca156c517400b82a24c9442c873100161ebc1fa4d97809200dc49286fd09b61cdc2a385031069364641a92d1053d334e35b86b50de93336185844c8013122c65293610011305e06f9316980713d4a21430d861a1a1a114cc03182e08dc1148f02982f300c778822d1e51300e1158239046a3be25fec2f505f23b52444cae711112e3e11c95da96c349bc0184b459e4e3e6432e8fa4963f1a5c60b4ae98992312a572c6550d72571c5fe4ae3a5ca26dc1b989809503390c0c98d9e9357063c0c6818b1b21242e0c6818b0322365a0d3c491034d22964b9880f12f11ff64b281cb13811c1e5a2870706622c7a383cb8f16c22ba44538b44814b438c05246d99b7e122c7ad467f9fee12342448dda8b6306244c585b11326260c4c2870712fd099e11882351da1098e220803e84c3099c13082628b932e1415d8ae487af3d2c7f092b90a8d07f60fe943f07ae155450845b98cae160cb8a43d783fa547c51a89dd0de6292c34c83d71402411c51543d79fd6016c0fe951f146a27743798a4b1356212c3ea8699059e26bc127864f26160f5c1088a43254619542e88a1f081a14c426385650a1907f651a85b903fa04a402d86b313ba26544bc8a2b0ffe1e5c85d8851226a292cb6c8a01135e1164b7c90cd147916e60fe805b059e2654126837322f628446698a2a8b632584b6c898683fb016c7f586f313ba26542dc8a4a8253016c7f585b103fa04a44ee89950b731ffc85d8851135504a60fe85b103ca016c36c87fd10961f543c2884d0fa220248b985b10c8207f433f86830d0a0c1418481e500b63fac17182cf0d3259ec452907f04021aa4040807d044a14bc20188631322263c31285b9130e524409489928b73190425a86630b6f0f6c1ee8f7a825317642e4967d0b6e16e45409473097612e433485050aca04a428748a58ffa16c4424879321e207f418481e500b653342aa84030daa19fc3418685060a0c2402d8feb05c2263c4c4898d0992157c2a5860122520f6416383c72af51ff60fe85b103ca016cb9c86d98c82260c12683730db107f62d88feb114a275c0fe8849187227520fec8a513ba3fac2d889d70cfe1a0c342830503fa1a5434b89db13a64a8c35489cf0a5e15a425a8cc283fb1ff40fe88a513b227742d88feb21a6213442787d10e0a2b8a452cfeb0b6207f4a1f82cf0d32229451e859f135621242aa8a11121628aa4d5c6992c4626ba452c5b10d323fac02d81fd287e5ce44268849109e45cc3e8870515c628c445282cf0d325ce442587852cf621243c990f1109a1f4485486410aaa283451384c9208e157c9368c4b0a9605cc0b886010bde11744d582bb2be242c4a68820d0976474a571c5b1287e19fc3418685060a0b3c2cf855515c628944858a0a95c718940f28ae3150255cc4d14ae3859e1764354852f2cde2b8c60193332921300e2cf89f7121627ea571c59f141e28a4485c68f2ad11c262af8a168b6316c44f0870911071bcca8f47098b6227740f2805b1fd60b3c4c1824d06e65a5a2d8c67f0d061a1418281e500b616c438486f30d491c26525840313311386359824f09c116c6a8f86f3149628e4a1f86390aaa285451782e51192) (ReplayFast.packedGroup 6 0xc246fc63b0dc6257c35b934508f2435499f83c50cb71adc57e96008b6f19746f843eb9daa37fa147d00127b216dc815427b8a8a257c1908de50dc6026c37986a109b61adc13d828d272e381c429831b072604346db82bb14d109ee19086e312be1bcc35b865b04f60a3c31083eb2c5e13a423d43eb92be1adc6a983ea8cb7026c5928dfe8643026c350828b9bf640fc1ea8fd681371a8435b809b0dca0c8432d828b070a3b82145c09b0642196c2a288df01d60a2c67793970dc21b94350858d12361a0c9ea83171dfd246e35b91dd2132024c6f2922f1235238653285d914c5237e190870789ea11ea32dc4f5050e11ea217d05306f10c8604d86e10a861bcc2a286b712be10bc190824104ea545c677847b267e0f9c99b846518090c8637086b70642257c075865a885f257c1448277050e188467783eb88f64cfc1f38b3708ca372a1bcd5e90725026e2a28cd1013613ac27a837909ea545c23d4379a95e0de4350847b01d609e414583eb0e0e1a0c30b8317085e2032383c6e30d6e477422690990126188491b82e3030a2c147388707114612d444647079c8a237c47085d920010de6abb86f0813715144af809b0dc6150c66886f30d6e0de407582830cb709e414580931aa21884236885309fe078c268806b218116ee18f82f90ff90de64af86b706420794120827508ca11ec23183f3267e4cdc60288c10b7622a2190d5911bfd026e37886130c2a18142a18ef92a66257c66886f30a8a1a8479d96a101363c5c07582831aa211e476b89ab06d20c846d5831f0cb61ff48cf83791b0e1a343838a5714fa30a45354321863e0be41908a5c9e77257c2a28de499a3151435b8289050e334427a8ccd1e0b185c2404ccd999a4772668c95f1e0a1b8c14485451bca3344143895f08f613a46ac83c49e434cec78fc3572c9d33464af86b707863344afe81be9e0b0a1c78b86f09dff04749e580250196580277ed595085a00bc10d4eeb84f20a2c3104df19be23dfc1ed8f289dc3059484c933508993b6e1e1817e9db3024407c81849b5736ac4b94ed78d6e024413c957f0dc64cecb10817e817b08a402e865d01793b56305925c9da7020c00c91a122160612767c6052c893b2641c89ee9d870f0c0e243eba40e0faa75cc6b72bf93ace22784329d3f09ec9234e93a67e11ea745c1611bc939d60b291dc9ce31b8c35b9601019609648e24e559cea3d22710c0912919381e13f957e87d71adcaca953307d6173a6ffc63b08fd372e60283929b5f301418d4b4987ba0f4c7a3415382a63b2478d82f71c0d2cae5a984b516912abea758e5e82332a4c160865d0972046254ec3312a822cac54e837d155d2cae7388f79064e3bf2148c29129e12c9630595c4924b383c7928f37153a0bd459284b51655046608c8dff124a3952151c05d02a7197470d40bd9b5e3eac7df8f051ef63ef47db8e211b960a8c0a9843f0b8e124401b80d701793a1e01884d107e100fe01f8f8307a23dea6fdd5bb0cba39d217ccdfb05f2388417b8ede9cc30584a5a4e059c0a40326fdc2f905ea0bcc6fd4e5d8b2e3f1a70dc1191dc121660a88858971f2e3cac642f99dae386c17c8f7a9b5f013402580471b5d394e22794f29c7f0a041634d49806e00ec01a8d48814f533c99b8e52807f0f4c1ec8faa801f003c0c7818b1cc1003e74e81951c7d001e72e8e73000e029c007803f1e4139d61ea83dd1f1100fe72e8e731cea00fa740c225044208a204dc0e9018e0334014809b1cf310c4b734e5d9cba37a201fcf1f007e355270fc3fb1c3d39760a581571cba197473c4e759ce6001c0074e7381c241126d5cdab2001392e2cb84b91c6e24947474e139c26062c0c88e929c27392c0cb8ec29b4f242c7098da71cb719747224dab8b2e403a6bdc0970955217621d885c950735ec6d54a73844a41841144a6995063dba190c3211f063a041928f08864329a473983211cb529a619183271dfd297e9b28589272d0de62cb84b51f8e29cc534837914bd37be30697209bd3052c0ab8e7294f3042453c4a8395063c946f48dee9b4f3b546d34e459c8a062c0c88e8a9cdb4efc9e690a09a3339dc1ee8d189b13066c6c44df39be63dec1ed8f20949f0aec5274cb79be63e3465b8f209c8b3ae40cb8e449b5b01246d64e6389223e426dbc0e11b6d396671f81911cd5393e0c58195032e3aca6f6cded07ba0f54abd4e0587ba0f5470c4de79c0a0f647034dd982a2379a6bacdd9206e066c7354d5ba056383c75180f3193d356635b8d4f86a61a1a6a6d59523812a1e15e90b487f708dc11782351ca23b6a003c0a70092001c6a68e651cda0fec73140a79c9e2a1a007c1571ab200eca8091fb0e9e1c6c0078d4f014e356a6a7c157007e353c8568d749ab335640f58e9e9503393c54089251cb2353270fce511c3d3966492803f1cc532dea2582bd07b61a1c4c88f7f196e16cc7694e57996e0814729c5ad0d0d394611293cf0451393e22084491e9d387e11882391d9d387607184491cae249439693251c7d380e0718e5d1d8e3ca474c80490466112442c4df581c619742248239124a0f6472f4df387b20f747994df187ba0f6479d4def8cba112411c8df1124a393a6f4c0e30cba11247348231124a383a1f5c3eb0859372621f8d969b5b01340258e589b573b641198fa09af708c411c8eea9aeb)) (q (ReplayFast.packedGroup 6 0x9fc149862101260a3423189531b5e0e4a10ec21d0dca0034828801904fe1adc1498621050e1bcc13e93651b4e1184052427d8526118473842799c1e3b347518f2509863bd210ec01904fe1adc14986210de2297c23081bd0b19006635b801903e305849b3401980321b8c00690510cae1b8437981c1019a076e4d580a592d625b44b789730eca25ea00cc00d00321bcc05240bd817a3962084d1210ea20f740e88597168902f60cb818b1d4902962ab847a81370a248c540859c3e0fec76382331e51010eb1780a68033003429790510de6311c228854700d2058400c950f08c6155c6ff40198c760fcc35b82811d3e0f9c235846108ca39cc205936f03ea0e4c5828b37021257a426286e51ce2032c6d387fd233e4d1c346883d0f62137c4d182bb1ab5004e005814d18cd003604d84f3001a13c426d85430d42151404280190086024431d846f016202942d585a90c1e0004a19917d14ca296c2168ed31bb2501400282250e1647ec0a6872d002630dc665946519c1029635b933b03e205fc3718657296a5882021c019010a026c27886a10a8613cc00684db008616ac2d4868322fa29942168319272e02946398d0713722f4c61040a5800a1a0c18c945b0f16394493d9429283203bcb5140438136003435b84f10de64f34042846f0c761a8427984db00861b8c745935f211209f413c831f1bb2178417c8df110a619746fa8e0280871adc04d84e70d0e003427886f3279a021400c846f015e151435084f30ef61bc4a3592d71d6618f49cb83f1038652e44d580a5180a010ca7c82b50ffa467c346930511c255044b440438506010a052c61f1109010e0ed81c31aa639b474387fd233e37c41bf80bc803302142a286a10a86003404d84f109e6136c35b86e50dc20294a4580911bb218ec23780b103e21a0c00093f7286645f4a028005247206040c28189003208940a6912119fa30dc6658043189d07c684495fc814b1b9404286a1070a026c00680850dca4b5c37084f1279a1bcc2a284f30d6e4d7c13e8a5f1bf20294a5c82c8814b1a8435b96010206367a042c6f30a8a1a842a1809b09e6139c00684db0d6e0a3404280a5267a1a1c18d860f15461bc2052c4db013613cc278800d0a861a84379827f051a1adc05286e326be16ac2d4868322fa10c418d800507260f0c10e92570ffa07c4a0288592815029604d800d09b613cc2a186a10a8a1bcc04280b1051a0a1c1b7877b0de251ac13d860f272e37940e189ab014a020c12381df14b9029647388d311ae236c3138c14810b0a3413f82870d6e1b94370935f0b521a0c9fb827b291637640588a73000a29a4000400d81360034a99920709e218ec846847c801b029404d800d09e213cc35b85430d42151437980850696492c831831f063207cc1728bc50f160a146cf8a7d0dc609d4afe8461160a58044428e7d0c3f239c46988d711b61776313837518290d2e04286f30a8a1a842a1809b09e24f3400684f309ce136c12f86b726f235b434380332b223a2c31d93b721aa4ee41658d5104aa08946ec8d0b05d636b407785e10bba0dc41bf89f2814b0214370800d013613c427384f30d6e1a84052831f06321e2c13a81f305ca33bc58240a58c761adc6b68890810b026c00684f11daa29aa006c09b09e213cc27384db0d6e0dbc364861f010a0a0414482770d42150c2a28a7d07361b8c006838706360b3c34182e505c637947908621160a013cb00919f0c4e0d2c4858860801b1adc1c98d5915460f0c1a98001043a495c8e080051bb2053461b8c67001a2fea042c09b09e2139c31d8085014a185c23e41f1800230dc61781570299029635b863b2c5e2c9423e40858c3e026c31d86c909e2139c27984db04be1adc35083930a864f3412b8299014e39440f88d5314fa356455183c306a6185c0009257238200146ec81091d0e05340428c37189e02945fd4a7d89061bc21a5c885069642ec42186c31181187e04d84f10c3e1184535c63b08f929a60a68cfd07a6332a30fc6e501361b2427884e70d6e18ec23e858d0c2e119423186870c3e33bc6028b370725187e27386170d0e119430f863b09e20a64b1781db279a533c6a98079160a032c081933b0379246e48d844c94cb16ac30b8e7892370c2c73a48539bce0f741ed8e1687d7246c1c9409b87d6026c42984f514c711841904a5d850e0a345f2485390a6026c32b86f30a8a1a842a183eb0d6e257c74580af08c218ec87d862104fe09f413c825514ba13a41904a5d863e472426d84ff07fe3c640279027006208942f082f90546038c7258aba83af075c10d45dd9c364f642ee81cf216a3fbc6a345e1936a270c4cd89b72a7e27222eec5e10bba28ea52bc97b12ca5b0c4b3491b980e0c6a152c2a51025214e04d85890dca195c35086f323920fac230885309ea0c82429c95f1b6243ec9b2818110a5237e9fb8d22859326ac16448539356216c164c96312f625d4164896887d7026c2308dfe86f337ec01f409ba392026a190c0af01622032021c73d008509ee18d83788137026c350832128961adc04d827b064213d477093452e250c862a2827b01361a8435b93e1199909ee350809b0a8615144af83211bca09ec1f586e30d6e237c18c831f10a609f4abf48df816218ec05793970dc6257c35b88df04fa354c310957f0106118c27f81f109a6) (q (ReplayFast.packedGroup 6 0xa3c1a5831f044a41fc6d6810903f10a3e35b865b0d0d02a61638e730eae52dca9991c90a8a136c35b852f102e02a4a5a834b063e016c324822503ca0a3a138c0850026003435086f302a6472435b924b058e09c427384f11cae492c35b84830de20d843438c731a0e4f8a151c7b7132e0df44e442718d6e3c5c40b83610de1054e35b8395073209ec466835b0de21814309860f2c5e4cfc27384788027021437986a1001a004c1d980a3284a054c925831f0632187c0f29517059e06fc6d388fb00b6467c4b08627049a09c43b3904b1f160d220a9c3b3001a004c04291c90de61a8435b835d09ce395c15181531d1631cc2f04153801a509416381bf0d6e395c3fe815305f10a8e35b800d23920d742738e57076611dc23785430026021437985450d424d6c1aa83c3054610ccaca907706be173a151c2c72a66088c12385bb002e1ff48cf8067015a1edc15183fa86bb0034163835c87ff39f41f7c8fb1cba294a1aec085001a0ecca128f3b00260d7437986a1037e369c6f98a4f12490d764af83b3001a5094009808523921bcc26d835507863a2c6d3835c8767004c04291c90d42136c006852f07660c7c18c861f03ca41fc1a59595044a418c7598e731b5a376402d864900860a3c2788df30213352442e810915010a3e1478e4b0806263a1d9c00d0d42004c1d991c90d6e0fbc27384f1058e054c65b43ef801a1a8400983b30d6e0b1c054d1c908f602a46f943b38026021437986a1001a492c163835507360f0c92b828486c7010c52b4355a3d21bc2009c08523921bcc35084db001a1adc1ca839903b60d541a983c30dc60b1c18d925720fe3764aca82291d662244a128da706ba13c49af800122fa0014009941886bb0b1c1cd8db71ab6467c4b08ef107ba1a249c44085a3921bcc3508543001a1adc37286e107660d740428db3012253fc03c806706c638841f784f108ee0614015900502a600fa1f7ce2112be13fc23a8eb886c702449dd84d107de163400d935f06c61a1a1f7c95f1df24cec1fd4085801a1a8437986e50dc20ecc1ae803f001a472435086f30dca1b841d9835d010a0c641a5906324961a141f7408586ba021401f43fb960a3ff47434085858e0212199c68315f902168e486b7010a02a423d84e702a502a62748152810b39cca458dd92392136c9dd820501520214540865d1ca902a67398dd909b61adc1f984f1241a0ffc000953326760fec054804f012e00c2054c333044602a46a5871c86bb472435b8395119a0d7416388d31b6601e410085ad26be0a2a469c39506b60e6435b8891902e139c2788b5b246d205e4af8e928c3f0c641728d9e87671adc00686a10de61b940ed83b30dca00fa306d3bb18e22d821d9c58d0dca1bcc350800d07665094b0082c70d6e076c8e485451e76139c6f28683063257a40a943b38dca1634b3086b7001a1a8437981db23921514297861f09ce13c41d983ef0c1a0c64831834a8c1b1b942c6966107661adc6b683fb18e64d9cb00860d2c3256521f7d1c90d42150c00686b702a60c7c18c907f0d060fbcaca843287670ecc1b3461f8d6e003435086f30dca076c2a1895f08f63e6c77c84e9267e578c16383ee8c1b0c7cb009619153a19221f7d53323921514350800d0d6e14bc7398153063e0d2c02d8de50c92079483f82251bb236b420183ee82a7395c571815307f729ec4e043b3966e2fbc1b4434b991e0c7a13dc3570729080e1548ef483f30b1c6f941db872a076c30c95e283b70e541cc82e12e66578c91b933f04f6183460085bd0765006635b933b1db657f2006c3fb001a006435b86a103b64b644a9868303f20c5a0edc3fb001a1bcc0ed82030dca0d2a2cec6830d0229e21a5c6570d6e118498d96e727920d2a101c6570d6e118498d86f3210a155c2308321279223720edc3fb001a2cfc37986a10032076c30f86e30b3a4304101438598e61ff2101c4c3167e18ec05786b7288a4cec101831f268a0a5c844838504aa1a1c64d8030840718ec1488203244e2c122cec3fb001a2cfc86083fb102e4e5c0068b3f0de61a8400c859d28963a2c235461f87f6003437986a10c3d205e1fd800d0de61a84372861f967e43042ab828a8527301418c420384064cdc017802b25fd076e1fd800d0162130c37980af0d6e169c9e693590802101c23681f50a8e4c6c01881610dc61b84149933b272e076a2cec1bf1d164304a2544c380da01a42a344819aae0f646aa43fb8c7600348288019167e1bcc2ab83fa88d739f405243ef8b3a0fbc6f843fb9f3651c200cc019001a0fec14380ab0aae32ca1fdc019001a02acbb786170c0e155c24043ef889242d21f4d4e91cee0f746ba42938dc6195cb1042858086295c086421d9a1a391a021ce131cb602f200cc00d0d6e414437980192676010c146827f0526087414286130dc6195c1c286871d160d6cb109638870b0b241a5c55706410b2622883e92a1d0a1635b8f210de1087635b933b0dc23ae4310835b2add010e31d800d00861adc00c933b0de6087478f86f0850710ec2248f58843b155c78b40438dc2003400c8b3f20a20b2c31d8b3f0d6e08749e6804308f9087631d86b7102e1a1c1ad8eb883e3481c77e953280874cec59283ef0085006600c81f10dc6195c37093970386495c9cb800d038626ac37980a483e31adc0f8821c84fb) (ReplayFast.packedGroup 6 0xfea076c54509ea13ccbb98474815b01e400381bd03e23acc8d383c30d4a019c2a280ed20e214ec9ae83fb194602b41ff40ed80f2001c8e480670d6e03b405880ad040216740ec8649a6be0de2014c0070c3e15142c486b7005203ee0dc80fb0dd5187e0dd80e72d921baa014c6a500ce01e48bd86b700520f0ca4f975503e208848d383952a96328c05884d117b9182e19283271e3917862f0818d1e1d17866d0818b1b25173e7c48faf05ea38aa2ddcfc107b63d922dbc33129c913fe07590c100d601d2274cf11202e0f6479544c3ab12405a240d2a7058d11d68ee8307089911ae0758074886729dc0c58ebb050a197474b440384c225821ffc2610b610fbe6b18d810cba35da1f4c3e91d6a065472643e9831e480a1d9c3b31c290f9642c8e04876738f432e8e32870b084c3524379a0063dc432e9012854b0a946d481931c990d8eb8f8f7686bf1a1c3528303234d0be615d94d0854b06340c58d98851f0e641ca8ac5246d0a168458ea6843b087468688ee84f7001cb244203a2fe430a0edc2a51026080c7a24153abc60e5208cc5450d6e1bac0de80fb8c1e4d9a03fd367037900a635286b70dd606f430781030f59004e75e818b1d1d003640b84e709e22d6c34340078026003432b80070052059435b811f005a03f407d90772dc2129430b8952801b054c003c029001a004c2758165000e195c07c905303024684a9c90ed02fe0b8458e809720ee5b84254400d805213d4279800d002601fc147847a80ff0034163800d0d6e00a427986e50de613ac03f83950d420de203fd5e30c3248dc73a402980fe41440098007023200a432b86f10cae47bc255860b0c2e11a400c407f800e00a408c80130cae150c378807f09ce3c6404b81db020a23920edc6b70d0e41dc532407f8cae1adc4af933b2a7246840bf8b1d1af500a608c80130cae001c0ed905104f601fc59f865708c23c6425280c70052009c38a423ba6ca3c620edc6f3001a0b1c00381db0026046411d41db83b6004c08c84e709e2195c3788545000e00340a1828f07362d6c91b828483b7004c08c800703b608ee32b83c50de1076e08c80130cae1bc400681db284a1a840038db107361adc086881705c20d8a0edc0131e3204660098119001a414459f82cd000e1bcc26181db0cae1adc2ab953921da32cc99d92cb163a12a410d8e5282331bcc0ed8013001a1adc11d82c7023108ee965849b284a4cec303800107e611f208cc0130a8a150c0ed8007030251e435091a12a7243b426d86e50cae003435b88df267605fc58e8091095203b43c494f3044a08ec4669043007e0be43fe81190eb9076e0ed815286bb118488c41db8026001c00686b70dca1a8437981db06be13c41ae949d16b64d9446f435f8d6e1b9435086f303b636c41aec35d058e003c0e58a9286bb0b1c17cc96112ce25ec1c082bd155d001e003801308c2162432b84ab035e1bc2003c007002600342c4828fa84a3c6213dc54708c25d2a10cccb312a5081e2ec8992800f001c37985570d6e004c32b8589000e07e623d8f9b08c2114448983e509490426230863708fd001e00680130b125b6c32b910b072a0b1c350854509b639cc00384f109e62d6c230893b1bca12946ec81f90f1208942db8a80800f001c052cc4708f5001e00680130b120b1c73996db0cae442c1ca86a10a8a150c26d895f1bca06fc02780c3018a020c11280072a665654213823b04320c7c6048ae300ba2a4c7258df2800f150c00985890cae15144af8de5037e013c0618083044a0034b6d910b072a0b1c73986a109b61adc05281f9000e392c54940a5872a0b1c887933f094a301c5718df31cba0422009c01320a202940b2800d0982004c0528165188e1adc5ad934e814b004c828800d014a0be41478db30026414405282f90de61a84006820704f60d748e6846a86bb003417c8013014a1bcc13d86a120a2376459f82cd1ce6081c0c481af03e2088475982291b5a37cc6f888530cba112401b848107d2165c25a931f1b790d2e23d976f08a24cec138818485f300340099051014a36cc00982070de21814309847f0de6155a147c1ab28f1029600986f30aae004c0528e8b01935dbcbb940a5801a004c10386f320a22cfc16680c9272e580405240c9801a004c10386f320a22cfc166847b08a209c414780c901490a3e06581be84e311ec01484651e6102966d380a4840f004c0a9c6f30d421b94006855720a22cfc166828a81533ce40cb8e5e802f045ca7a401389b6003435b85430d42151437991c9002613d42798153284a5dcc6668ee1089a39d484c82e305c23794103801700f236ccb00805b07fe467c72280a8802f0b84a1280172d62019c06880ad180a06141f096011b4e23ec1f78fbf1ef639ec76f8fb31e6637a411a8049007211148fd42078a8650942a2820700f236ccb009200840f005c03380ad160a3a1c0f8843282a7004c279870682132a4c79b40a992c225d45688966810b181c7824013a3921bcc350800d010a004c0a980a91b6601e4084800d002602a46d9807929fe0244a1286a10de602140a991c90d6e081c138828f030a512c99d428f9cc23b0a138c17f070a4cea084c34b063102a60068085002609c40c082c70eae52dc0c486a10de6054c8e4854509b61adc73980a909ce13c424186f1296a06bc6ec8b5b0d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23244518895113619c4af748038d3226d238ac353078d09e60e2872903121bd435b85872c021b8c885865b0a2e147409d8393072a54cc5a1825f20ea58bc865871504f11ca60de851b038519d638e901087af35f471c8de307ae3a420e2c1c52c350f5e33a883486473d2c73783231e550a5639482951e9507161eb81c4830b1ad41c5818487af06bc145434b894e0d2c8c141c58a7a07121a5c6170c1e12aa0c2c3d7030907160e28cd306ae032499d95a9038a334c1ab834a838b14fc0e280ff0a2e032440095a91005071629f81c50a2603244008803267a334c84a480384e2186cacf48018d724a1a38ac3dd0e2a35a200dc6b906b6006c34347ad9abe39a46dd8e0f29be453c41a475d8e121c7638e875d140a157c4fd475d8aba15a4517471d947227f42ba8a2483e33fc40f88f508c1336ec7af8f5709161c720cfc08b033d07e6ac38f170c1207e2252c4612aee1292141c2830ea51d5e4d1965713391c860ab902b1ec23dcc4508b8e8e3b3c946dd8e0f1ebe3dbc02392f7006e40e238ac2bd05760f743908dc48e233d942448f5a8c3b0c5448d92370c121874bbf402980524192384cb491e4e0f547c347079a4e32d432e8d3e8dcf434c86c8b208cff16ac2d486170c1e5b8a30fc61f1d6d196e02881bf10c10fd632d8a3907ea288a32dccfb07ea1c22324ce111c7619747184129863e04a418c42eba666088c171831683c3528c17581e1052d187e751865d1d7d07ee0fd93588b774d640fd828d1e0515169ba8662840f18943148990814b081c4c8401388c23c5c613847a801b004c0c881971c8d001e003800d014a1ba43078e8a87f730141cb40a5801a001c374860f226602949cb85450d6e0fec15288a48b6319fcba98ff68b3b0e541c9828d06351516003800d014a44cc9cb81bf0dd2183c37683c30d6e0244acf454391da0e4a13fc4a910c10296003800d0dd20294241845104fd14ee264881089ff122469544c38c4e436cb9b44a9a06e56047354119a2fe4bba052c007001a5b24374400d800e003408c816501f2529c0529327023a4cc427597732aee48dc37581b32c7102960068119294e029223ac9910bb22b0a235cc050639102e73781951e95100e064957087ff3d2c7378efb14c238521fdd33b25990ac625a84b905610d7eaa684d884f705ec1738030823309ec8288b3f023249541af80070b1a195c35281670f12297c254417d81220d6c0be43d781564cea1afc119001a001cb24827b249232042ab9255001a001c23f847b1bfe18cc228840b0a8e00bc53781672abe08148cf87fd0f6e465213dc007233a09ec08c800d0b1a0f5c273835f11be0284562435f8d6e4cec343836106bd0f5e2c686e70d6e257c99d81812a720de449192cb06c2427c6a688e886bf1b9c2c68f4d120229bc2548ec52dc109ee08c827a86431a344ac4119801a06cc1908091000e1bac30786b7023241441eb9065256a567a08cc0910dd6183c30a86b7233a47242a2835f26761a9427f8119030a139c91b868706824cf4a4b807929510f5e59f90c102a50d7e22880910dd6183c30a86b72392151499f933b0d4a13fc99e9497030a52a4840807906810c86006800703661bac78b848308a213c413fc54702ce1a920f8c65d1fd90766ac48985070227ca056c97b12e225b4400896a805318ec13f8620801b00a40069051167e001c16581d902ce495c2198547240e101c4b1897712ea0aec2ec8f7680ff02b47bb4029800e00340148b3f20a20b2c5628a5f0d6e07640b3807f0dce0d040a98c81071a18dc049906482a7155c1bc402982a600342c48029000e2cfc82882cb158a1adc2ab895319020c841e1838f05da07c453b83ef10ca1c6c2d8872f057a104470a4321800e2cfc82882cb0a5e1bac24184510a8e059c39483d7052b0f4c7954153801a00a40038b3f0aae32041c691a68053001c8288b3f05960de2006c0070d6e00342798d3b0a8a11d4352400d805216342308657000e054c006829526ca12a402a8fa517fe4b6a14ac00d0a8600a42c684610cae001c9b284a900aa11ac00681530052495c2c68657000e45ec52f8feb11be0a9487d8a4f1e7a1edc8cf400d82a600a42c680070d6e0034342829525b63e92172c63b1bfe13c423e42958052495c0a98545000e07648f383410866090c14a840283b3001c352415382a600a42c68461000e45ec35b81d9001a0b9435b800d000e495c3528803067a10cc562835f267e139c1908a4f1ee10b96230865707260e6431d908914be237a0ecc3531f49054e014827a823355dc37540fb8c760a6a076ce971cde197474640ad9df6171c7ad4029800e15142a1917b0d6e00a407680fb09ea13cc27597731bde11ec23a86871dc239d452f84ff20d6328c05640fb81da00a400385450a86136c07d81b90d4a29548d185bb02323ddc70a8efb02a208b470e41198cba37f207dc007226e598437592bf00ea020c352833d048653e42d88ae3272503b62a286b701da13d42799773199903b62c48029000e03b437383c322f60e4c1ca86b70d4a0cf418182cb001a2b1413f864881db1bac30a85450a865984041807522f61a94121811902a61c4406540ad8986016a014c545000e1adc07d86b7000e1a9407680290c3e019c03c8589037a1b9c0f89253234e3acc05680eb058e0034651954b05ca) (ReplayFast.packedGroup 6 0x7c60b7853a826715743f140ed81da12ac2a08133031244f42194133895603b428d851d00120e142a0853f0a0641f41d98151006e3c4c099847303e208bc7b287111eee3d6c0718597082e568a117cf1301c208bc8038ff90b2e122490e422fa0fa08dc32e8ff3009a141424293970b6104ce83e83b302a20fbc7398133045e3d943888597050504ce8038ff90b2e04ca117c2370cba3fcc0268a8681db0afc25580ed045e06240cb85d71e2508be00484ab070a0ecc01b80ed0296012428188350e7a1cdc11782351eca3ddc07184490dfa154411682391da23bec795830f051a4efa11ac22f095603b42818009070a0ecc41a87370e96052c15f8e7308f207447b28597096a3c4c0d89078845f12ac076850300120e141d988350e72454439e8037029603842bc80ed009216e4803847308ee16f47f894c9046a08bc7d48eef061e0a349d845b9846e4484222847303e115e62dc83ee857f002425583850a8214fc1d982bf01c2382a15fc0ed0a0610cc41a873d0e4e052c0248a77001215e4a3083ef057e409c239822503e2365ca648445200d0afe15f8f651b7e12d497b42bf82960afc15d8d97125a12e46ee44798956002428183ef0af2529c1d985d71e2611e44b985970b7632a22ebc513051d16ee078815102621ce48a88f650b730af4a1045798a0610cc53b80ed029603d438a8130869703d41a5456d88c25b9a260d16b094d12ae00481838d92060a252c2bb10e5032620180c888f3065c076443394ee10cc0c8851b1e25119e23389fd0aee2892233c5610ad627ea201c403147215e451244038ac215b4517426381aa220206fc0df04c50f2e07188fc82fb05440be42eba4a60baa13dc17904f50de60ac8c448697052c44f43098c4e197a164c4670b710a2e0a88dea844f089ca83427d88c658fa0ffc24303fd09e60d488d48477119c49442198c8a566a0a7c36117d9000e0a7800283d716142eb41db81b607aa0e2c56110a9069634692c682fb036c4054153a0223b040d28fe481fb08740c0828f06ae144cb88819d032e3a0a064c97112fa157c4b94093975e06640ca8d8a8047065c0cd8d948013002435080230a7a054a011c0fd0013008c69d8009004634f448d40238a7a002466982188013586c049800919a6008c048853d0805008e01186f502fa0024049823b0a7a03240118cd30a8205f400480932d724c4437a8da7015b25ac4b889730aba02b2011c17d01260024011851503b61bcc0be828a804705f40498009004614740e281db894e039ca2b41c580461bcc004817d038a1c1c2bf80b8838b334c1bc40238012024c0be852d0d8e1bcc2a0853d19a614fc06486870516118421284792a1e58bc021802304f105f6b0d85130012024c66981c503b632cc0be41db8dea160c988853d04f905f6343933b02f907163798cd30a8214f428d85190a26024c29f80090b224a8c0e2933d26ca237c84a41c58de6334c0648687038a0b241a1838b06a60b9c4cf94250446076a164c3cb1bf507166ec81c50716509474082c8838b14bc0e242c98bc236dc5278308838b4d942f0873303890a3e4008180830f129c1a584ab00aa301a049c47b1f36186c78b853d0a7e024c23081f92b0e244c6ff85b90a2618dc37a828e819f1bd499d818706ae0d6c84a86f081271a94049861b0a7e14f413880c9001255c429e83e70c3614fc1388009019e0b22049ce730c3614f478b80c90012473c37986370b220de43ae8f21008616ea014c09300510fee35b83798a825ae2164c53d0dea205c2a085030592160c13e42c9821a5ae468c82bb0f5909f62ac851b0dca26ac056427992e225cc4be855f0e1107164b8897312fa157c4b98cc312f9002600486a106f103f635091ce8013586c29e80fd038a023c02782790012032416486b7272e11842dc96e7274e195c28a827d07f641d20e2c279001203f40e28729037e334c37a86e307860144064827d07290b2600486f484f300242c386f4801314f407e81c5001209e4260944301ce06fa13cc6f3001203f413c80c9059203f423680c90a7e150435a81c50a3a14540e08687284a4e5c0118a6288db0e34a1242c9859212949cb42c98a8214fc236902701ce023c35a9073272e0b24123922521961a1a13cc1c5001206243908db70b75002600480c904f10c267328e0d1ea637247b14009838a1874184861f0a36376428c81890a0636dc30483dd1b8a3e4c7c780091f2d187628986b501921a1c28d80fd1bb207142a0853f0a3216140c48503272e1ca46db80230c3e0bb4304865b0cba0f747d0402386a60e3c14680b12a1e008c016808327a2091a260c16525b20e3426042798d6a254a07ec53d04f2216440b816525b2047c07e861c90bb1b0c345964290b314f435a8953102f5dbc04248138b0e1ba213cc53d04f11c862c284a70a3a06fa38ad14f10c909e613c961a8c9305246cb428b8e3a3ffc7b6865d201d09e614582790c921bd4371910b07cf0e4c1ca936f0c760f9a32dce2f17023a221f3c47f08f60f9caba464984f207e40c48e730de616ee38e8649168a00dc1ee872084f309e4184c1bb051509e60e281890e5209e418481bf0cb6145c09d86f30d6a2d0c38a8686861309e436381c50e52161c2c285590a8214fc35a836f019211ec23f909507ce0d4caba950f06120e3c2dd8885111a)) (q (ReplayFast.packedGroup 6 0x5ba45bf8b670de60dbc5d1855d09be161c1c28aef23b62d2c5d4832f114d07c603a823b0d6e5ba400483fb0bf2156484a82cf08f207c40e58a7e83e30dbc0f883a1073e29620f8c1f114e22964af7879b2d2117e6379969c87f75ba4379836f0b0e204cb0b83850c0a18f41cd83fb0bf22bec5a78bc7114e0cc443982b72d1917e61b785f9071a18442ae95ef23b61fb419790bb1a261ffc4ee461195d62d1c5cd8ab1056e21ca2fcc5f905ae0b4c58945f989921a948d9832f253e17e4af78aeb168e229c5cd45f98d661f9c3f690bb2bce5a444148b070d3a2b5a1fdcb6d16c627bc5708b410d621324af785a104221a743f4974521522c6493b838d155908ee29e800904760fec26fc1cb14e90fee5b7823b00120dbc2fc9297107a20dc1fd8a6709be28aa2fcc0090b9b072c54644df85ae445c34584c92b9257bc9398a7125462a2a11dc53d0012284403a800906de14bc5b7861f288e1a8495185f90c221a2c94b883f107a20dc85488090f62412c30d84c909c6137c08583f30476173432d8b072dfa2b5a32dc36f231a27722e6d4bf0736195c2c38935168227bc57092730c961a7410882cf24ee173483a831b155a103426b81f319c918465b78b7716162f245ae8be309920b5c8c688730f2a470c939936f0d1e2f7a2fccb6f0bf21a2c94b883d106e412c30884c90cb619d45668b0715ae0b4c9394675a8aa4634589465b9682497c4f7461f86de292494b8837222e412c30d861dabde280230dcb6d15f646345a7461196da2ca4a2a8afa8c1351543cd95ee8bf32ddc5858b3516ba2f8c19888a68bc30dbc94b45d78d86325436045bb8d32306a2dcc6af0d2a47d489242c5aa420e8c2af8c390ce221242a586ff058916c61cf96908af30cf404142e5a1e61b0441b911720322e1a03ac53d001201d437a82e5071215e452542e5801228d403a86f50d921a8400484c102a61ad451581fd0abe42547b683dd1f3d01d626080750a7a002417283890af3284451a85759456271c29dc3eb13b90b9600482e52a3e28d428ac9f109370e8c515899513ba30e481787fe87af486c3f942e5801228d40a9c53d0012284400489f1074628ac4e386df13b901d6004807501974ffc51a407586de002429e84c100ea2eac5d28ba3169642e4b874075801228d41b780090a7a1304065855700ea5a2c24d94a52021032e06583d71421032e2ab8153015a16140658ba52021032e2c2868b2022032c1d18b5f05c913060048a4a89570e8cb3c902f18710b961728b4e80eb4a5c41b9117203201d42c284ab097b2d3c8838afa8957157c17783d51ee901d625580752e1e2d3a255c68b099223fcaf78699168d126e5f38bd717562f2459a8b5d07d70ea436f43d787ae28ac26483eb08f259341d182ee88f32dc41fdc1cb14d90fae5ec81cb151d0f5e9548a8c85cb0b941778c6b16a10bbe2af83d685cb2dc406583d6815b02b45d68b7f174a2d9c5d184592a4219c42a540ad85de0fac05681f9074613241728b6287d70bbc34583eb16da2e2c03a92970c9a17e442243eb83f20fac1eb8b7085df0bbc5e543ef87460eb457043eb899207e417783d7172219c489f43d7a0da0ece4248c3885df07e42648ba105cb4ea494b41f983f2157c2ba8b9083f32f642ae8ba080eb2f2c03a8bc281972dc40658b7882a72f9c5d58b7717925a2c26486710a9618042fb90b716b903b617780ed0d8903f61f9894081db18ac4c840cb8abe2db2056cb6d076a2d3a03ac5691715002603a8009015a01d429e800107e6185c30396cc815b02ac16340758a7a032c00480750a7e18dc71f82c726b20a1c05640cb801201d436480cb00ea1b240048541019f479c35240cbaa3e0b1a056c4ab08fd01d629e80ad0012033ca5f86f501da01d428984a30936032c2ab83b280eb03b405680cf297e1bd4004807529fa155cbae815312e503b605680cf297e1bd4004850301da144c28d8519019625743088557050e254c1eb40ed815a0024253851501960a1c2ab81f8819f01d4056800905ca1bd437180ed0dea1b9407e84a70a2a033a172c075015a511c1e64271884a00c2076d47b20dd01d605680090b0a03b4260908500e908d623082e481db14f40048235282e091405682c71c7e013c03a86f50d6e4e9c076895307d501d6074804f00e908d605685850e422a8c1ab823501fb1bd437186b7030d02b629e80ac819f12f46a7839281970e6491b8394815b00240658557019e146c056911301f9033e13886f50aae002406583fb019e1bc488983ef015909c62ab8009019609c428d8591161a11e478b86ea88f3155c8899249043a02b2138c5570012032c13886e907f72c3478b42718dea11e4808975d1729033e29f86f50d6e0024b5d8271019d0fbe37283fb045d032e00483ef01d235fc9cb80cb0aae09c21f7c00907de1bd416382870aae3c5cb0483e687df00242ab8189161a3c5c40990031afa378c1f7931f091614647fa44ab88c6569a03ac53f00e90f5e6f18ff52006122c1eb4479a8ee404223bc6130c0a11fc24184f10aad10ce31390dd10ad0fbe2ab8674876734f404d402380463a3c0c98de08307189c86d885681db1adca2386e3013500260048183158a03b2008c43b0021068e21d81a2870b161c91142bf81160f2a141c59703a108d6a2383c6845f242c5c681971b11) (q (ReplayFast.packedGroup 6 0x237450c834d1416131c51c869708da15642978a350c821b5c42587d50a1e17a44c78a35057a052c51c864114321a5c2ac86d7109a1f44314866321ce11240c4858b090a1d4a2f4c46d0ab214bc50c834d1416131c51c8697146a190436b884b0faa143c2f489eb08f227044eb869319aa289238ac6930bc117a651c83a314321a5c2ac8a350c821b5c42687d12152228444e858b144a12148fe89a90c0217bc15d9573216257c4a68814b089208b406c8ac8869b1c5450c8a3908da156429785550e66263c1a685e90c350d3651a8a390c821a5c36b884d0fa2263c31482bd0cc6439c22488490f2627ac12683a32bf230d41a68b57170623b2399ca3914321c5451a86410aaa1a5c23685590dae21243c996b3268650fc4f5836f13820e8c41d89a88e2b1ccc23687151432156447d8a3491fb549c51248fb931e28dc51c89392da91c562368a37143228e42ac8a352daa212437f871508f24d1c4e047158ab228e450c8a37146a5b5442486ff13d6329c4e090350e2923de34f82d7105123be1c592d691db1a5c36b884b10921f543c9911f0a1e2dac33b938491d305a4b2948e787462cf488a48e5a15e2092470c55502111c4661f902f0e2111b623688dd800e28d2469c56f172111b62368a1907ea2894469852f14721a5c15a8a350c822a54426884b21521f5488f8127038206fc1cd80b51352534430091fc919b23dc7d8446d91a623742978a391432282c51a83f5144a190434b96250dae28dc42588490faa447c09381c1037e0e6c7898a0b1432131c51a81890d421f8c3648d1b08da2d1446683dd0e323a92236c46d284a2704b5986930bc227aa0c2c091030a36ca46ec8dd22f61a8451c8a1907ea28d451286410e121a5c2658a950736213442587d10faa47245188d1b0c4a237c51a8189090a26a4af895b32ae5237e98689fc91bb1bd451c8a1907ea28dc51a96d51eea21241ed86ff11b7472446bd1971461234e51c8a1902d228d432096531449078e12d82e703c5220634288808e2b2f3438a8a388fc71f8c7be83dd1e7123366b083dd1ad5227e0c6931e912b1a04bc18000912300041f98b5a910330041b6485987b60f447a248558b4e4cea422c5991aed205e1b9944c90273e1479183dd1e851f8e1ed83d91e4d066e3f18e4f1c920674721417d833605f2405c15f297120164028f3d07a23d2a3fcc7f91d360f6474c47f987b63aa23f1c18f03163a123d6c19f275e520a3aecfe7032a3a52399ca3714722864512962514151c868ad92f68e2b28dc50c89eb13ae28d45128a3109961a5c16b96d50b3e1a248fa4711877244ea383c6970ceb1a644e9465b8c4e18a44cb461f9fba16647eb461b946a2704308d54713ad17e64c489d11376551c50845e9992e06cca654013802618dc36945e185a60dc4b0545d78d6631722e6c6412ca515ee3178c628af30e8c88d88490f261bfc7744575867e15e21f7c3ef0b2a165c7fd45158466326226fc25500610fbe7ff859920110f9e0f9972880270f9c37a83ef00263f241ed961480271bd400944c1a572479a009d00b02b2004c808858f0b1606242429003088e1d4a009c63b04ae3f2435c857b07b60f648438f711f4635fc95c8245178a4304009449b81164bdc07a8c2c88f3560c0d9922e88ef1fac61d43e787ce1bd41f7d00b0b32400a1f3d6350dea3f221c2c37513d50bbe7148f8705ee3b9a046c55f099202320fcce41032636720f8c1f1032a064c6ea41f19d0606646ca407583f207c403a8cff0d4214fc29e8f2f00124f84bb382ee83f300240fc85d7146907e603a853f0a7a3cbc0f886c90156169c2d6800903f22f3c35281ff190907e603a860f102602e40f8853d00120e141c481f8870b01d43078813017207c405580090a290bbe000803b0b4e34e45418ccf088a5d8c0ab8005129e17a20f8c1f10a7a01d400485572f364ffc2c38d370b2e3492140c6a127c1033e85d9338815b013c02a84a680eb07c403a80ad019e0e2c16341f98aea2842067c5d7015a01d40679609058e0a1c23b40cf815a01d42a0853d001214bc37a82ef05020e1c2ab91e70ff23e8c77682f7138d02b605681f9019e01d2177c2c700e9033e2a086f3058e0e3406741f980ea0b1c29e8557050e0f9a0a9caef174e54fc5a540ad898202b40fc838d02a507e60fc84c10012126a0fcc00913e102b629e80090dea02b426f836f00121bd405685cd0d16130423c96f314cd02b629e8009015a2eb45d58b6717460dbc16240ad80120dbc0568bcb17922db434596f3169d02b629e800906de02b42c2800903f20e1426083ef05dd0e165f38b772d160e8c7f341f980120e6c52482ef098102b605681f917ce2ddc5cf86712c5101d603a81f1801228d203ac07503e20e14379823b0baf00249ff438583e201d429e8009070a137c5d18587274e0f0c5778b7f169615741d285571fc50fee87886ff0bad0e160f8807500120e1435093ff0b0e4e9c1e1910b0ef618f438483fb17922bec5a78bc70bc20e94108869d107e20f4854878524ee460455b838716510fee35884c90aba2e7c5758b47173617841d282110b421a7441f974521522c8c93b838715610e160f880750012511c11d81cb070a2a3453f8a71232642bc2f04385870a15842b58b8a870b29fc2ae8a7084770f0cb0b41f183e201d411d80090a7a) (ReplayFast.packedGroup 6 0x34ec002c0050086084c27984350d49001605386830d4a1b24002878b063600041f986170c0e0e64143847c800b010c05386a500ea1b241b785a7000a05a40928007146a28f45248a1f232e20dc88b93fd1455001600d81e5000a010c05386a500ea1b2400083f322fa169c2d48125000e22dc51a8a43147a292450f862b0d12554c62f85db086a136c059867f1456256450040b38dca0f9200dc043014e1a9403a86c90d021a0c18d80b3024a001c45c83930036032a059c0a70d060c6c303860f00861a9403a86c90c320e6414c8125000e0a343788a3501660e4a092c0a72ef21a9205cc0ef028102ce1e193fe814f16a42d5804300ea5b8435080a700020fcc2d38d2109fa321451d404380861aa202cccbb07b633da021c059008622449ea842f1a62228a021c00107e6185c303847d00020fccbb986a30c321a0c2d385a900860dac05986f3017219c41e38d0327b23412059c00525ea0164a1680010b4e02cca1e942b024a16cc0ffca3f06ea27b2092cc7f0b3231f2059c5a70b5228dc51888a1146648c441b904b0166136cb1a8001007633a45398cf30bb64522059c9eb00b250b40b185a90b5a0494a2182ed19124f0c4eb96350ffe29c2021c0590d46523c1888c590d9200941b680b31a6204dc1a68a35008625ca053c00107e61a0433d85a704860c3c05340ab8b1a0f0c2c5405980b200041f9977280b301640ff889527da10d43418557015622446d9829700f201dc83841ff80b207fc48c86831146224420a8b3929fe0c7407780ab2c22167248cc89500020fcc50588a3196222441ed8b3901de16720ffc8950002169c2d68a0b146222440ff89512eea34ca02cc05914de246400083f30c2e169c30385ad14f24bac23e4a79a87a1864341836b25ea00042d385a9063a2b8c0558ec929020014a0e942b2862176c4a8800a92332254537843527d90a5e00083f30c0e16b4121950a80b329e444a800107e6186434186070b5a10d41b58919052e090c02c950a852f18643418607063a0a5c5714a6f8002169c2d493d914dd29ee0dc939894f34fb444a800107e6310c5054a77a6022a82539c15919d129c663b894d191924666748cf3123230ca537d4151a6516760008ce922ca30ca23cc1590a6d10be07c940f1a824b3423c8ed886db058c3418311085e1b94bbc428d8c321a0c372836d0b3907fe14681fe94db4e5ca034a6b9fb616647f04a6983664922533c199031e36a20fcc1f9031a062c6c64a658012001a531cbeb06d91836306817b00612986116805e94bf1b3c52ec0750d4d296e07194c894b32b6c1b24a578c9e0aba422c8451af1293e7048f1d05ee3b2a09bca4f026d048e9e596c50245294e1ee8f2c949f133c091495fa1120f1a4abd6c50aad0ee67dd85950771253e35c960e84e300c45f996ec815b02b413884a680070124001491781e2245a2a0c5410a7e020a494c3a90d32457c87c4925973212d45ef42f397fa37dc1798e18924713242dd491ba3e2525a489d3eb25b21aa247ec0ab11f919c61d1867085871664161490b84aa2fca3dec55d0f7904de9e593d30a4d048e092812325b204da480d6c5279623fe6b390a310d523f612b86391d9e3b54310421781d6085c9af48fb80f231e2476c1670a8d23a65958b5c90631a74325883091cf12d468a43b98b323ef2067c3b9019e5a4215cc2b90305237e1cc8f3c83eb09540fa928091b70eb4b1190a722ed1e0619882bb074a08441ef8781230120ee2d082d104220cc41d29512906308441d282d106621e1a410c3a50c9649da26cc62f22210fb626c933307da175232ac24d049e2a5a2dcc5a10b7111fe1d18c6488ab4c3c051845508fd174632a84210ba10be6127839f05f1086632a82188ce30eb456945dd898e17722f4c6712e32239a2eec6b305a61a4c97d45798f2e16c2261c79b104112de2f4920e890f0e8c3e890a9049e0aecaf89677090e5342259c68b0d122d921a6c579069a162432b84b3221627aa259c5892db628d44eb84b3146626a415d963310e512ce32b883b13510d3650c8579069a177446b89fd144a15bc51b8a350c4e0f0c4a28a0b0312275c41884b30d12472451844b38ade189c4a28a0b114222748e48a3113520e9415d86430986461425984b7066e0cd4a7445dd8af20d342ee88d78de61a8a41dc83b146d17765128a3513d627f450c85dd146d20ee1cf8c2a903f207cab94831ac2248bc58b482786624a320d2c3310349186e22f845d2d5d15e64188a3914321a5c51a86410af226a41fa8a250dae132c46b884d131e42a41d6902d0412275cade8a332922237a2bcc579146a28e43208831143227041fa8a250c361a5c36b884909961abc4eb82d1104e28c447985550e66282a30dc61b131d20c64f58a191472062451a83a307ea2894265869721a62124878884d0fa242a441896ad0a9618042f789a9057657c4ab994d1089220ea2bcc57911da28dc51c8a190d2e28d432083f5144a5b5490c884914161bfc46b8b1711b5235e47495828af328dc50c8a3913d6235c4c783f50af1235e4f588ed146e286451c83f5144a58cc1d1911b2c4a212450586ff206a235a476ca3713821a3451c88fd14312376198901c9077036481192f68e67212c424927d12ad150e2a186d08ddf465c35f862f132117a690693cc88db162484286ee869b)))) (q (q (ReplayFast.packedGroup 6 0x28cc15d86cf06de21ca08cc39f023216c23abc6f312e608ee11d834c8c070df4aa2877f0f9d16b62c3834c8af30adc1c095ae8a27144c0034553858a39fa2a4d44106620b04494946118f513ee1ba824f1852199c335890f0af102ce05985ac868f1614301855909f61d5c51a8a3107464104424879321e221a435d83470cd219ac34785490a950d1e312859f2cc621ac4fe83a32082213435984590fe20e8c820884921e2282c26485530f8a0d1a435c6bb0d6a18942cf83a3208221243c9884d09b619d416785492cee0452434c3a32082212437f8869146e0dd4b9b48698d1228da3abc60317860e8c2ac9041109a161427d8bc10b3e2e24312848715f11c5626285f489f7289438a8757146a27f41d19041109243c427d9629141513ee35a84cf0a7a19d42aa84fb061653323abd663146a28dc4fe857b0c4e25144c7903514151c5651a89c10eae3594820884910d21c5450548698d6a14f42aa87f791d6185c655471589921c543e2c69913ad1d5e1d19041109223d451b46558eda258a301c587147117a635986028a93180422c834916fa5b1c5c944cd8b361fdc3fa87d121e23094af842ff8c8218a41b9824d05320af491d890d07be198c118844902ae076a129c16915d107ae37992b482e7269c08ac99f018226cc4d491cb0eae04544d080c1136626a44cf82b113621ad42af83a3021a26bc820884b10921e143c98173134a133c29e825313364aec32a81eb0b0a26b42938695024e4ab44ce4253818226cc4d4855f133e0e8c82088490f260ac44d8899d0ffe25fc128c38d272905ce06089b31352157c4cf83a32082212415889b12396132c34b85e113361554a1f897f0532028c4704115818226cc4d4899f056226c41d18c3b0fd657bc4d18115272905c6267853d11d617d4294830b279504564cf80c1136626a42af84590c9a0dbc2f4817302e20e8c87b88490f2630ec3f595ef056226c48e5886d10d2152c3378677099a0d2412892c50dee1be41c6872313361cac87b884b0efa073c0e69325125a0bfc3e2833909621bf2060c9af2742030408a96d9134226a425a89a7134a257c8bd89a30a6204ca08ac0c10de6257a060d3a1018257fc4d089a90b0e26bc25a899d133e0e744d3855d1fb103064d389a927420454060855d13420e6c4cf899d05ae1acc8e589af0de626c41ba86272e6e482c41e854924e64a8c4d641158b0e48544d440c1934e4e841cd85870312267c4ce82d71352472c4368869135e1bcc4d8929506ea189c3c197370d8a496441b860104a2094c0b891172042152c4d184c50cde133443596c5002a1be420688b7024e06d439887230f7a4ab408a80c1133637341858d8489c7156c265910d0a624b4c2714a878c4e2562541c68509de0c62540d33318a915c634b8a950ae2132c8964963921a0794b974431abe652fc218465582de258a26fc25909bd13f62d589f5073a2782076c65505ae03b20cec68b0d122e9a0cdc19b033a13f253ec413014d250e1c0894294f30edc02382f88573191415c4a7397e61a1a538c2bb1dc529be0b492de92bf26c44d2899f23962674b5389a6877f0efcb7289d2800300044af494f8002253a10bc001042d298e000936890170004405430d80020c321f3c00107cd28ee0008eea80530004014428f80020a3a400c0011001026e000809a92a700049b3401980020062148c001052125460008e9e92430004afe4919800239d246dc0011c4523660008c1891a3000446848cf8002233a13ac00104e922de0009074889b0004226489580022362448c00112a5203600090fa813b000404e478b80025442343c001246d1a0e00091dc8d03000499d449980021262182c001060919fe00094948cf700049e3467580024df2081c001020519c6000909a8c430004837414f8002053a30cc0012349185e00090988c1f000486a460d80024222303c0010c4117d600086868b83000435c91ad0b825b122f9c3b513bd176e1708a628b670f8c20c45ad8e66416205fc375017d16ae1d69380877b0ed41de43bf877e4eca2d4d3bb0c19169e932883e817f02fc6344137826e46aa2ced70f13b915be86997410ce91456a488a1c8a0b25941bf897a89fb066c0c88e4f1c8510d63459390885f434487f869913b5106e320864d1401105eb4289e487cb00042e040cf8c9e033a1b6c64f11b50c3e1d29276858b2b2caab40d381a64d2a158c37505890216322808485330dcc61a429780761412146c047182d0a0625d82b083ff1ac476e40dd806a0372092c159124104769dd8ae4819700e428a40b38bea17ca053c56f1e1902161cf90b080b3111420b4043931e0dcc4f5401b89ba106a002c97b06ea25a2000c01b00b21a0c0028001062e169c2d680848003006c0598043014e059400083f30c2e0474448802501d62032059c043014e016400d80050d06169c2d693d3010a0c5a053c0a7003601643c5800518e61a0c18d80b30de642fa059c05900361e2c0028c730d060c6c15a85a70b52270c4e289c91a0e5dc44e340a78d4a016602186a11a761864002868300860164a53836b285a181c35086cf00020fcc2d38cf7190a07fa02cc01b0b4e16b4002868300b20c74042d2eb1121016600d804302ce479a00dc0050086006c350944a80370164002c00107e6001400d8b0d0109006e00280430502) (ReplayFast.packedGroup 6 0x6fc2ac80f502960e6c0bb8173011603540238189286a4bdca6987ad09961c9439191590d3e1cec3a2874b02ea07440a685b705ae3cac0ad83d9066a3bec0e9807887c305a405a815d037e39bc07a829701160624281858706961ce43a2817506860f1a0aec17728860a5c0bb80d51ee2136c0dc8f7501ee05740c484f309ee3dac7a881410b2a110c2818d1e852f05dc0b480b5038606f40b98f4b05523bec00193c10b0e086cb9984fc82ef05cc04581891c2a054407981771cde0a5c39588c50e863dd40ba81b92e750a5e70a81512b6e0bb40bb8e6f052e000c4118294852f06e47ba829f1ec905de70a80f302a200dc0b481730116035402380b5031232e409381bd073605dc3a5874d0ea2456439b87430e5a02ec1a5808102ea194434f85dd05ae005412789330f0d05de70a80f302a205cc04580d5031207440ed87250e8e02ec0ba8177052e1ce439693250c1256da14bc173049e19440b480b5024e06f41cd80f302a200dc04580d5008e06241a580810d3e0b5c2db84110e62005486187870ee60f649f940158a061214105820d2242005421b840f07c2089e2168f5a83b738540a881890e5e1cec99295b70696020426d853105da0cc42818f6b1e56059c55e854683a7140c3ad8039105e1c3c1a485330f2a3dac3ea8c470a1a10e47a8415b864a02020a6c16300060d02040c14b25f101e69998ed08017529c7b84003852e000c70a81d300f23dac0ad800b1d4e06240d581b3035e39bc7ba8dbf0a0e165406a91531a3901f63a581d0800701e47b5800b1d4e089403e8189052e06ac0d981af1cde3dd47b88dbf0a0e165499384f701aa136c7a88443000501e60e9832f029a089c0058ea703663dd4014d3490699002e0148dbf01aa074c0ab81db01023d9403c8f65044a165c2cc8f751ee23dac23985191ea22cfc22084db09e6002c70a4079869a140c06a808b079651847ba85231cdd00a60e981db01020cbc03c8cbf284a18ec2379397094200a4274446f88de3dc21ffc4731eca296c7a841db83a60cbc0c48d630112076c0ab88650e321c6c38b873b0e860a540da81bb1cde3dd407a94090ab605da0edcdbf1846358c0e982250312055c44f871903b612c47b24363887621aa14bc1d3029b0cbc14a40819ee202046b181d3044a055c0a68f64844f01d4274414d81b600d47ad804d031210ec0ed90151d4e45640a68ac92976165c1ff8dbe829b3d6c36c848907fd02067ad81d308e63d947a8815701c6192402684410076089437e87b3029a01f404094bd15920a5cb7d41d380fa01e40408f2b14aa090c77d8f7703a608547b282271eb63dc42398f5106c60f8c1fb87a90f6651fc324c485272e1b62113cf2b0486074c7b88f77044e11ccb8f42279e5608541218ed1007201e4040807d14aa3bec0258f6501c60894324870b0eb206246b782ed29d2165c2cc8f751ed61464476822706fa45ec12f88de8c93052c0ac81511cde3daca588e14842b2a347bb41d39e5601e4040807d14aa3bec0258f771ac6074c10a86491eea06cc7538a8d044a076a324cf77151a06241128f2b1eee01e4040807d14aa3bec02582431da200e46b180db134e3dac0e982150736448438587310e9245447b887211d4e06aca538e6f0c923852390cd631e560224a27826104263854079841122f205d210ac14b02b205443b18e6e83a7358c06d82431da200e403c808100fa295477d81d300963ddc11281891e9608546df899d1cde06dc0d48f751d4e269c7b58a8d150205443904a8d88923d92540cefb0096076a4d3c15908961654a74499d8312089403c808100fa29541218ed11df6074c01c8d631e9608546df80db1eee052c19380951ed64c5439e813510da21e62838ea707ff06c47ba40958296049c7a58d6301b63ddc03c808100fa295477d8243044a02541ff84db100a01d447640959da200e40258cbf10f23d4422291210e161cf43ac886d2a123a9c04a82608ec73dac390ce150b8751a47b8421581b63bec0258f77010e0aa4a4387250ec64db410a83270b8601fc737806f1ed6056485545178a2e19fa131c0d50e42098a205d75728850afe07c81d0853f054415f42858e961d3439b872d106a536414f41d78466046e0eb8ed0821f01d440240f99366046c14290911cde065c7ba92cb01f238542058a691e7a06244ce8d63134e3d944d28e0b009226848908731021e0df485a49b39eee26b6119822d1da24ccc77d499d8236267484849a7806a4d946b149a5888e10ec2208f6b1eb63d4424f85192419046e4d286a7023632fc08149a5831222f40b081891eea064489e8ea69343052c0a88e6f0bfe38524cfd3651b7d26760c493649337266c6e38f9909163e524cdc99b1b8212246e1499b891a398a4bfcf9d05ea38d24b1cc0d17ea257e1cd825292871a64941492d8c5e250a47ac37d0f6e2722470c0750d51177604580f10e961d348ac87370e861cb43ce883502ea043c14f869f0bb9205e40b8c5690db03d4193812e90d7021c01a828c890301d424045cb8c9608442e548698ac20b5c127903b0cd215840b79025227620dc3cc86bd0fd617bc895423d847a2a023f8c617199105f6246817c8f9f1e2c35344d98d5a13623b7c62f23aa1dbc135477fa3d61aa23abc4cf116d16b6379875712e627ac2d680c10dd2488c51a860513ae)) (q (ReplayFast.packedGroup 6 0x3d6c24294e2811f45443a280db102d00a6bab896e802b4d8c97b400b81f225cc001cf650006023c8a88d4500163dac22385990006358c06d80291cde00546df818903623dd428381248007002c7b58f650b3204840058f6b005239bc0c480031d4e0b0c7b2400380061d043f0873d00163dac0148e6f0296012400a8dbf03623dc47ba83ff0b2a018c29c4003802a36fc073800b1ed600a473780030312043c09a84e5106a0d2c7a58323064e03bc70a8ea71df6523c81894a92d065092047c00b1ed600a473780151b7e062439c808f025e05342728835069603bc70a8ea720f640c42f69069284905360148e6f011e002c7b580151b7e141c2848f751eb6127c9cb413580163dac0148e6f029600546df8189010221e409a412f8e720a54087c00b1ed600a473780151b7e06bc0dd8ea706f23dd2047c74d1ac6036c047800b1ed600a4737814b002a36fc0c481d1052a16540dd8f74811f358c06d87390e9a002c7b580291cde052c00a8dbf000606240e885951eea06c40dd8ea71e9620140408089073a5d540a6400b805239bc0a580151b7e06240058f650b2e3dc47ba81b103763a9c7a580f5011e1ce40978323021e358c0448805073a084c0a6c1a103b61d1a087c0151b7e002c7b285971eea06ec0148e6f03623a9c07a81890296023c39c812f0646059c7a5886d1df6269407180490006409c2288f771ea200ec0eb870a811f00546df800b1eca165c7ba81bb00061d840878165029a039c813878908a23d6c7a88f7707c6023c402414da2a200546df800b1eca165c7ba81b11a89043e3969151002a36fc0058f650b2e3dd40d88ea71c2a1044176810f18a6358a087c0151b7e002c7b285971eea06ec7a583d31e56059c0018abd204d023e04780e720e65774768400b9eca00a4737814b0312038c0058e15021e454c41a410f805239bc0058e1501c600546df814d035e3d2c1e98f2b02ce043c7ba814b0312142c7ad82bf089e0a120a6c10f1eea00a4737800b1c2a03c407181891d4e4f1464f92e9116a518426d8f5b0a06113c47683311e55043e0148e6f01c6052c02480151b7e000c0d881bb134a3a9c7a5946f25d21d441938efb1eee154408d400b81c600a473780151b7e002c7ba81b11d4e0484a30400b821e002c753410f82ca00a4737814b0312043c0148e6f002a36fc00180e7204e1e242288f5b1ea2142c38684ad069500a60148e150b863dac00a8dbf036e3dd42ca80291c2a102c1a640299c1600a400a8dbf02a206dc7ba818902c500a60a8810b002a36fc0db8f7503523a9c0c4874d0e5a4c940148f6b2d6a16547b88473021f1c646b14029802a36fc0db8f75036a3d942cb810f0699005600a8ea70052053473781ab100905360ad8f7500520054753814d1ee2529c70a815101aa0624274816702ba0a140b1d34903a1057621b844f034e3d6a0adc029002a056c7534029829a01d400a8ea7029a3dc40c480291eea057498f8d63267a058c2ab90510309058e0a68f71197e139c2fa415d802a3a9c0d9815d1e9505360a68f6482bb000c242858b018244dc15482211df5056e0d98804829b3dac06a81890b32111c09281218a060d32089d4990b0101e602383fe802b01e40ae8e6f01ea052c0b4829702ee05cc04580d5008e000c0c48cbf02261d1c3a4873b0e4e0d2c04080bb0a060484795816306260c1c1888ed10072005477d951504421a8c1e392092a6a13ac2a34121890a140c001832f064a13a477d831504363b440179341086e103c113411380f20bb40b480b502ba06fc2ac8e6f01ea052c14b839b02ee022c06a80470312067c0ba834302420744089943525ee534c281869f09961c9416b875b078e053479584e907b20cd418a81d31da1053665f861705da000c189830706223b442fa8f3d06e64bb477d82210d4613ac1af411383120574737814b01aa04840e8817301ea022c0ba824f068601e41768169016a06fc14b839b02ee32fc242865102263cac189830706223b4479e8373068a0dd40a683c70b0e185c2fa815b06961a7c3c382151299056e001873f0ebe4bb477d822106be13bc2758f66829b0c4479e83131da20c1c1768e6f01ea05a4001818901021cfc39c875f22a24bb440b8efb1ac629b410d82210b0e00ac83b835f09de1b444ef411382e6194403c82ed02ba39bc07a8297073605dc0c4832f07b213a418a82670226093c1928203225104860b9815d1cde03d4045818902ea093c03c814b052e0e6c0bb80d5008e1d2c3a891590e6e02ec1a580810ca20b5c0a6869f0ca23cac3c38313002a00e4768407983be05cc03c8651052e057473780f502960e6c0bb808b01aa000c0c491ff1e5604840cf8175049e0f640a687370e9607440ad8773055a0c94115811328aa1e643f595ef13a1056e12790f10f2657bc8949455161d04860a5800303121d1c3a487450e761d341a5815b03a23bec10d933300563b4409093410a663daa0efc15d1cde05dc0018189197e47fc79583e10e8e1cec0ad8efb0436077c35384eb0be90f860bb829702ba39bc1f0817300f203d41cd808b0312067c0ba824f000647fc795865107b210b4861877321e21e4cb56912928aa2c42216c00323fe3cac192842d28aa26d2216c7990fd65ab44e9414d81020b5c0ad83d9218645fcb484079852e05747378169016a) (q (ReplayFast.packedGroup 6 0x45ea0b2c2b7001505766da818d1d3904ce37992510d9902ce05986f32ead02ce35a8591016604b417482e702661b241ac86cb099e14f447191ad163a0f94303849d0a5104ce09682e705d21644267853d11c60f341b4825d006210943bf8528825b1ad433a40b38d6a19d49ca812d04ba164423486b50166127430386c722f504b617382e90b22249c471803081671ad40b840438166025450c834d02ba27ac1d080431382275c95b87830f262a2495d404382ba04cca8f8043131e02cc04a89eb07420d3450c89d7025a0b5c34f87ff0f2a42ec3c287d510a20cac197855302ca28e4ab38a3482cb1ad4b4e86a70ab214bc532850f03fa1c520aec133256a263c08682b7026b0b1c00540b3816604ccbab40b382ba282c0b28133144a03248c480b31512581409a40b382ba25cc0999189141628940b280c914720e244e089d70d26132434c82d1016505960ae89730266511c4fe8165141628942339189099211642a587e90fda42a485d8135256a043405b898e826b25cc54489eb074204d20b2c13322f505764d48a3502660aec00182c70c724ad4a8f8a5f13d627040a6c32f2a5504ce3798a3902660d340b9814d141628d41d6815d0ab2161482089fd23f228920aec14d146a04cc1a68a0b0de628e40b9864f0d6a2894264863702ba17d426b84d502ca27ac12781671466275c4f588a3216e16ec02189fd09be421a0b3c3ad21fe213485493df010905961d682bb069a228c5f589d70b7627f484384611466181c108870082bb28941a6817314720b3c342815d069a275c95185bb13f9058e951871c829b05349ca415d9466191c4eb415b8fd221345c3414d829a1bcc51c414d829a0e244e089d70716263caa38a34829b27ac0a6898f049a04cc0c4836f146a16b451c8641216e275a0a6c9eb02661b241b7943f0de60d341a389c105a6289451c83a3024623ac50584c90d261f142fe4135a57648ec4e0838d131d04ce09a8a2512e61bcc51a8a39029a0dbc36487e513d6325c099414d92e6100c51c83af20822124878884d0fa242a43208a25114222749ca814d141605b40b59193099227f42a586010bde11744d482bb2ae6295caf882ad01b2576410494910f9628cc10786fa829f0f344774135944a25cc0b486f3146a28e420183af208221248788135029b4e549478a0a826b06041c4813387162704308898e825f0e24970411b8712552431c922f2b0646840a741179d5a1b94755410f8a7a001a083d12f0d7d03e61e6922e81cf19041d182ff21cd036e2ac85c10acd032e15b876e812b0d344b9408f81ee145c0a0407f9112044202fc2cb001501662bf9477145e15dc50240178096478a005c1331ee204d473792a51ed6016475394a71c2a059c7b2808f1ac6036c00189a101f2002c2cb81d1050a14fc54280070acd002e7b88f7500164a947b58f77026a39bc02c8ea7294e38540478d6301b600d400189a101f2163c2818519106a3d6c39e89ad00bd002e7b881351cde4a947b580591d4e529c70a800b1e7a023c6b18003134203e400b80070a06041a00bcf71002e4a947b58f751eee04d473780591d4e529c70a800b1e7a03e40018cbd197229d453f84c9251e1f9c03f85030a322e047ad953305f60bc454585c5105101fe7bb8133026a39bc02492a51ed6059c0478d6301b6000c4d080f90a8e2cfc2c68451089e17447a88a8b0196046c03f4017a54a3dac02c8ea7294e38547b2808f1ac6036c00189a101f2136c2788f510882005c08b85970f923dd4087858d0b1e121400384be801704cc7b2808f00b23a9c9528f6b01f2000c00585971ee23dd4097948b030239bc04a814d01ce155a0a6c167275a0d02099cf71026a04cc19184e9025f3d9402c8ea701f2000c534812e82673cac09a8e6f254a3dac02c8ea7294e38547b2808f1ac6036c00189a101f2518c969873705ea1d2c79e81d10b2e0a545348f74825f3dd4092c59712e5041e078813117021ce41be8d3481cf139c147408f80b23a9c0018cbf0d024b3203cc107051d016609284db00f204d473780f500924a947b58167011e382c00189a101f23ddc10a805911da140ca3081310e7a1c9c2a88ed10486409c6df808b262650d458d813301ce3dd202cc08f254a3dac7bb80f908a2113c7b28f511eb6000c9b289791b7e1b6465280590e4901e69528f6b000601e473784e900ea495a03cce0b1e5601240478f71254a3dac00189a101f232fc44a8e15006e25cc9b28dbf1eca01e404092d329a61cf419c84b1224101e60478f710006268419883352b6e01e4398408f824a136c9528f6b0006358c09781650bfe39bc0a68f2b02b6023c2a3415b886e3d945c18f76829b000c09785ff1cde05346b1412f9ac604d4737812f029b053421b8f6513661c7a0a6d2a51ed6049426d808f11d904be79580f91c2a358c70581351cde530438d812f0e76020209ad2a51ed6000c65f8670825f1c6c39783310821023e07a92a51ed6000c4d080f90a0601d4098808f1e790496001812501b6035409741259ee24a947b5812501f2000c279896c811f023c39c412581f238540798c9f269a3854992872b22b21cc401b80031eca043c0928089011604be4cf8d62824b000c4d080e71b7e163424f8f5b13661012087d2a51ed603e4281851b1b2239ba073d2a51ed603e40018c910176) (ReplayFast.packedGroup 6 0x157489f41db8d3a31ba0d3c6f3033a001c532848109d1067637986a682a70b1c54d800a81db3df42cb8f7a81970adc4ca40c5874a05ca037d6dd0055017635d802ba74e195c35b805d018a00aca5f839b01da01bc5a08ad71696093c1ba868b252e20fc41b90a920960d2416788b715ae24ac242818908c2080c9518aa716b20adcacc864b1b4501be076802b297e0e6c32b80c500ba4e9c35b819d019616bc0a981a715c20dd4037415382a62d9a0d3d3a700ba0314015865701da06740659231107e42a441e84c90d122dbca5f839b0d6e54fc49a8461254627bc34e92731042076c16782030be906765b68afb17461a2c1ba960c819703b401594bf0736031402e93a72546032c5708aef160e0b5c1ba868b09924bc2065c6570b12118407693a700562dbca5f839b018a017435b92a30486069c0ce8b75174e2f6c16b824f0992032a0d3c93b2546118410a8633080e0b1c303824903ba069c4f78ba925822b020d3c69d03b60e0415b81a710e615d44188b1883b72ab455a82d706ea1a2c2649056834f08441c082b711c23bca076d3a70b12195c0158b6f297e031402e86b716162ddc4ad8b5d049e0b5c0768bdf26562f8c10a8ac723860dcc43940ed97562f24264839b0d1e1184585966d0197192c34e8211293649cc2068775056500ae062805d274e162432b86b7048600ac2e8932b01962c2c5bb8b5d177a2eac5ef86b305ae1a7c263859f0d1e20a482a8795158e24eca2a918d02322cd41b781de819703140158589265601749d380cb16822da45b38b7116ea1a7c0d385312e1620f43ea846121661034b7340cb818a00ac995805d02a6032c57a8b4d2a7e2ee2065c0c508da00ac2c4932b00ba06742e8839b0486195c35b84c701da2d4456b8b5506ea14c4127862b1222041c42e8b13059e042c230893b0aea032a076c4c7033a463a015c05d149211b41cd80c500ba4e9c2c4818900560dd40ed80ed15ea2d34b4a929681db0e6c07641db86ea2d2c5d48aef2a7e229c4398ba706620adc593936f156903b61ba868b098e463c5a88ad716b21a6c48880ed0ab62d3a065c319063607944a880cb154d03b63459297107a1ec496a87d525a64432015c6ad16822b845b489ef16ce2dc45dd81a70a62131c108868b10762c64899802b0d42414459f822105963c041ee8ef68057084478a81f704460884167802b047d031602e8a49274e01744f8805d018a03b4a9f91c9147903b602e89dc818b01744d7406f85ae2c04344862b0d8a076c076405d8b12195c062805d02e60aec03741db84920466230820e81370aec0b9406f86ea189c3598645049e0e7c03786bf0cce19ac08c85b1016a562c3cb406f849e1914359883f106e42a482594d12bce02d4ac5405d818a195c02e800708da0e6c0b98645049e0aec4ef82d700de291451085d30d521a7c104832f0f0d01be15d95790761017611394bf0736162432b80c50d6e090c23092a3050a1034212809b00de18ec101860704b2137c5fc829514ca14f4aba916100ba0dc45678b33162a075c597405d8c76181c12483490f2e202402e952905762c24581863f2bad017602e82751476155cafb406f8b12195c374893b2546026c1118285044e099c12194bf073603149d382c72386076c126837300de0e5412a86a10a82091c8da81e515b208ac3b5425586e60a4a037c41f0b12195c49d92a3274e01bc09c8083052641741c841db95322b0c554847503b5026e14284250b12195c11392a304ce118412193a70d6e009c015809b04aa470c147932d0a420a541c88a7705250a5660285f485273ce42ca8f34851f1adc32b846104aa470c14742558c760954303428f844e195c35b846101360a3c2c48956851f1624951902b04cd026e1638275013628ecb4f42858b1215b2133cb5315fe2f540eb8bd0844f16241138243809e015425742278d6e195c2c48227042b118449d82150c69089e11380c484571d9c3b894d1016a3c62113d1c3042626c4522958910e6277a10ac1fb04b209542a08bf8842710ac90741dfadea15d40ef420f8c76181a101c63b0c0e096448541f7aaf255f20efc25903be137a0edc69d0576466c2e590c50be2207a062d3a7018a27ca0ebd37f0ff624720e9d2a3000e1aa2062d3a7018a26dc0b988271399031635b81d7018a061e02d8674818b16240eb81d30c4e11b49d3865702e603144f290e5107e1f440ed40c58576162489986b700ea1a8444292a313de0bac0c380c5005a00940efc6170525061e34584b316764dbc10882c715560e0477940c58b1244cc95189ef110a1a8403a82bb0c8a0e6c32b86b72cce4c1441f85d921520b240c380b5036a03141558271180a2b7c0fb831683af074c3138589274e195c00381d713ca439441f87d102e6076e31382bb2be24174656893b0595075e0b989e7057627a42ad893b110a417435491c9059615d44f68f730ba25d320e9d3a713d5069e2ad8b6c83430b5c34c8710830b05bc2b0905f038a1fac420902882ef18a4126837308aa0a620b8c5ff1232149a059c555016505b63e895f102e505ae4b4952b12c9059e0e5804282674abc75a40b3a72a04cc31c853d249a02cc35a838f061619d2099c53d249a4e54099859101661ad433a86170616059a04cc099119d059e471838f02e21274212849709be181a099c1330dca))))) (q (q (q (ReplayFast.packedGroup 6 0x25ec014897d000a20dc80c970f12cd03e60b980f912ca00a44be80c9025e25a4067c2d306e2033a097c02912fa05cc32780f912ca04bc0b4814f04a504be014897d02e625cc1e0812f12da2ba44b8412f805225f40b9864f01f22594097825392c20df415b944112cd04be1c59394819300a406440f992e604bc4b0838d005225f435780f912d2259c34c82d7272a4dbc4b6897112ea1a3c04641778c4a59bc32f81df208e5b7c22581590bc60b0429b40f9805204bc07c896082d74c7cb23412f84be2584097802912fa07f402d8641127a259a097c9610c6e04bc2aa816b12f104be4b0812f02ee25b44b98969005225f44b8965712cd05de014897d07124e544b9896d12e25c5c014897d14de2ba2097c02912fa0a940bb836f06e625a49ca897312da25c4b8b8253025d0a96314897882ef25e43328669005225f415e863702d615544b6897101921a3c90d911d12ea1d9c42490f10a9616fc30095ca82d700a44be923d02ee25a2002c6bb104a48c44b0897502d640d48ec896d000a4a5a0b5c6bb12ca14149344029855200a40b5897b07021414002896123b248bc4ba86e302e618ac4bc82bb12e60afc41f87d103be0a944b542bf82d60aa4282897b0702258400291d9246225d2154c2a912f10ace16b834885530b0c01482b30dca25cc154896102d625ec0b982c7057e191408786a100ea25b43f1868b0b2e5372161c02905661b944b982a912c205ac4bd8979000e0afe15e8173058e32b415c42b392e605ac4bd82a912c218bc159946b0b0625c44b786c3107e20f441b876d0f62445c4168601057e25b42ab868b2b3a0fcc23d897901460af413742bf82d625ec15489610c5e25cc15989710d8620fc3b6946b0b0625bc41b9117105a1804b75845f0bee216c42f82bf239225d44bc82bd039a53749c6956b0972178c98b42bf8d1247244ba42b392d625cc154896102d625ec4bc809d857a190c25a81828033027400c42a992e605ac4bd82a9056647644ba919710861e9441f87d10c5605cc917839b12ce25e40eb82bb12ee0f7c0ef832f03a625aa159c16b12f625944bc89670557209c0b942a982e625a40b5897b10b6217c155402982d625ec42d885f0052195c23082a90c1e25a40b982ab876e25e2154c961114a00a44b9816b12f625c42c1896f104a20dc88b882d0bee180441f90a90eda18bc32b82a5090a259c0b983a5056e3692152c97b000a0e044068960852b0aec0054029852a00a427c88a4853325ac4b9855d12e10a564b98979052a001c4b7896d02d614c42ab900a852b25e44b9880f0ab2511c4b5816b12f625e4313896d0d16471c4b8416b92f225cc379880f052a144c3538173065e0aec00582c703d6220c0b542958de61adc2fa82cf052a1814367817306de299415d819d00160cbc1638c1d03d625a214ac6f30dd605cc1e282bb256a04d200ec01d0529080e00e8202852f00744b1428f803a137a142c01d14e509fe00e85a884f700742ed4271803a1502133c01d04e1098600e888084b300742ba4255803a11aa127c01d04f5091e00e88da84870074607423f803a3042115c01d1809089e00e8c00844300745ff4215803a2fca107c01d17d5080600e8b3683f3007458e411f803a2c12041c01d09a100c600e803080db0074041406b995a3d72034ccad1ec1019e0338fdf0b323f62033c5952e4d017e35b86750aad0156226831880a70e2c1b540518c821512027c6252d2501161eb859a80431a843f1401f8d2e48d200ec05f1182014400e92a71172007443e821500be2304034806700aa01ac03686f31192559c4258785003e4fc40108d53241e22c444c886e8043019c03583c70596425a00fc0510042017c4608069003e04a49ca811e8043007443e805f118201a402a805300d60d0444188c911724dbc2ea88a911621764696886e803b014402f88c100ce0074010806b10ce4194022905b04020b34130404590fa07e4464869900ce0074832886700a208541cd805500a60114027806b11720b34ab382bd0c521904aa3884d1092214437388770eda1f443c987a501ce198c02d820f0d42175445188b1039a16642ef8f551b720d8c6ae420f80be2304034801f004201ac0948317023e0804a66863109ee16f20fcc05f11821bcc10788b880a301440fc888506de085402f88c100d2019c035806d10fa0884433838d27e20cc41e3954f1162229c0b9422190fa01440fc88850ffe1e5c85d90a910a20884aa788b1104205ca110c87d1192559c45c41f9842a017c460806900ce01ac03683c307160e24464887d10ce4fc4aa388b880a3085400f801d20ce2184110806700da01a403593f1009e014443e8341066207e2110c861042a017c46083890792017c4608051009e1bcc152421584422184033805500d655b4b3081691136089c464954f0b0e162445888b90596228c44b888d01360852113c559044e2234326951d0fd6213c36b869910f9089e2c281732caa225a110c04f00a2089c4d5405f844222e435d81730dea017a113c1892341088645c954f11621aec1078173057608844428375094a21f2110c06700d60b2c027805104420f0c372827e8443228caa788b100aa013c028809310c211b47618587111a225c10ac4b508263d4a107c86f00bf019c03582bb00bd07de317879102e5077e321967e83bb) (ReplayFast.packedGroup 6 0x71e1d78697038e551c121830f03960aba0e3c16704fe277c1d786412e82212437f884d10121db431482bd0d2e15f4028844907024d1c8cb83df04d2071c0e4823906761e343e685e522410c3e1c08434855f0ebc3209741109a1db413f8629057a1a5c2be805108920e049c883df04d219a433581c7039208e4157887b21490abeba0884b0f0a1a5c58f967b2291090e0c4816b86220c9202cc16b000a01640b3919e80b305ac00283af00b243fc42887a5057a1b5435d838104860f7a02cc16b000a016495181cb14650a5e170829680b30abc195805913c50abe195816b000a19042bd82ae80b30cac0b580050daa1ae44e786992a8e26e4170867513ee01644fd9219055f059c19c416b865618a415e864103120d04426884910a21db485487d10f261e942d5816b068a4a8c44580e713c6273c35c9547137205cc170867504960abc4fb830f13f50d16195816b0b560d0442887a510921e4c42687d121521db40c48629057a190445780e713de1ae44ed9547138a0b8433a8a0f145205cc12582af061f15e419c804307120a5a0b5c16b0682213432090a90656161418789ce82d70d044268641215205ac187c30f02e505ae1a0884d0b561904854832b057a273c0b9824b055e02d4a818341109a1db413f85d903120cac31482bd13b205ac2df434182e6190419583ad2ace10bc95189ce8673280c9518a44865705cc195825f05fe1b5402186f4865718a415e856903be436494d432793a659444ea4325808628da13fc629057a2c84192881b203205cc1d6962d209208243b8864104960abc94d86af0cda5594247956704fe10ba192c81b0647406418ac1732c5a1a5c106427fa1fa273a0f9d2f303dd04360868a40826b04d450f414d8c4e1574b3393ab107e19cc4a34135826a0c544f38a2106ea09fc0f989d2826b0c5451186f3143e05cc15d814d02690c5650f864113ce0c5414680131442262c6a189d2862b19044f389bd04a60b4c1d183710a92274a180c6571019053644189bd000e07ac0ce814d13cd09fe3138c6883e7288c825918d0181020e638827e80270c048ec8a1b2b060e1c91782e10d721b540b983cd125e05e40bd8a1d0d0e0c5404181f3208611342778012862b1a1c1f693728603279c1468a2118d6274a146c9e71432083442489d30f261ffc4c5943f0aaa4dbc5038a17198e286a129c9bd13a6094c51083bd02e6190415d944106de4e5450386df142d094e106939d109108ee426820daace274a086ca2f149628544e5823b041a1bd4129863b099216bc59885571a7a3f241c982570c4a04345268a390c8a0aec98293870bb2574c502425386fe2932106c23b041a285435a8a4b0c4a27d40868a3913c2095c15d81d7148e23c41668a048477292c0a9823b15360b1c4cc89cb041a285456e81e90c5a16bc2cf89f5021a28e452386450496094c5029491214224143d542538d621b72121c32f2ed508ee37a8152841b272c525817785a627841b88331183a05ca095c4d305d217d2001c0c9022a4e540018a4b007b1bcc8bd400387120e2c00183c306a62a6c4e5899913c2043416883310c06092c5208831148e18c435a86751a1d000e0958389021a0e2c04d82c72e66000c125806f1396278416883311062180c5238a41292218c4636400380061b24021803d14ca3d9a01ec9e1007a2812095c38b1332260c08683a50de6043c535823a822b0324095817707160454086836f013608343148641075a0bfc1218871136a1a64ab38b7b0dce213419a83370eda42a43e896cb226257c404384490519090e125836f2a8e2754021855f253621343b686550fbe2762106c641130251044c14177822a0e2c4ca89c713ba26bc34c88dc82574e5406441158712088434340c99422090c0f580c90486095c31c838b14120d0c50586d302ee28544dd8a0d1126223c4e8864115aa4a0487c833105a2079442589290f0a52841298a07003e4adc8fe812b08ba117cb57820d0229094e0b985030c82274487c884b0f0a1df41688331125222640e58a0f1b22084cb43830082ef28544dd8893111e27443208ad503fe1a6487c8c3b099621344258705140e1f443c2817713ee4a8c5078899022903261218a09019248bcac18a0b073605a450a8c4b098a1a1a121c253043328542fc8a09062a285450582e1043205a456a86b518961314626421987120b84121836706d6092430a8a710432173450342198abe0e6c820884d2152190410c8a91055a082455285d304222aca10cc55f208221343e890a918761f5c320862921ce433c0ef84bb1346086450394d1055a1a6c18785c709960734a698510862b283418a82538de6094a18aca151412282c18a85d9064621343128ad504331f4453881df02e6262450789f704960862191c55f06450c562af8625062a206c80c832395aa410218ac64114e219820c3c9b713ce061c4f2431380de0c460e5800485fb161c17e42ff857a04d217ec18101650bee25a89e285e327a44f1919313c9026604c8ca285d719bc2a542cdabde0b26a1c81de8587186c2a542c192fe3f0a15fcdf30b32204a154d4ad1796156c5df42a58de64a9a129ca71026904be4c4889301ce279208dc2d307460dc433c82fc81f319ac332837327050326917951f0786046a04fc09f02fd001606480048053193cb82400581f2)) (q (ReplayFast.packedGroup 6 0xd466d80610172337cadc844f090a098c60981b519ae31c421884fc817301842d185a10872338c0a3848928ce1d2a03ec03519b6168c2d0859f0a061474039ccdf087216cc9fd87b480e300d466d84390b4216cc3d387ef00c606240d481ab1826335c248811280c701c40318ce680e301c42ff8c31006a336c030844309ba052c3b0879f0fb61cd429a93250a06423c63040718bfe30c401a8cdb0b42018c67384430b2a13740a58ced0f521e7c3d98735264a54c463080ef211e1ebc28185b319bd018e5f48670806b018c01a8ca117d20f741f28cc080c700d465080710356018a038c035194201f46308ce300e2339c2c98447031200d465080e500c201cc0da8c13053e12340458c3101764f0439285030fba14e2039c063194101c60388c6100e602e2038c18919c600d465085a3291603fc9aa8e61035233b49968cd70a06304c66f82a729ce4d840384073806a3284085808b00e5042e079803708a205840c480351942338c07280610b4a168c0858c13036e33b42cb8147193e1d2c26d86f7009a012c66f8c8b2b7222b40618dda8217338c01a8ca1053e01f205ccc03186101f667681b900c501ce60981b500c70f5466b4035806a057a01cc5a50b4605040a180ef03121bdc03e403580c63304671845119e2058407180610b4a168c11c8449007231d4120806d178a03ac6098bf7008e00d480a8087021602e437b4039847200e40858e6127823184618827302cd018e122806300e611440afcce701a3338c2cc804080c7338c03080e901d6304c5fb80d119ce111c031886a81a3021c0af806117d2168c2d083cb19da22f4a45851b037231840a08cd7034600b466f95252dc1018e03180eb17ee03a4609808701a2057c6718599038e30c40be8ced23ce2fa417683e5031206b49e28c60838f16645f485a30b4217fc9e081890a060694183867b19be10649b09484834b062480f84db1a3d059e2d2859f05ee07ba0a5c5a30b3e13741fc414781c60a0a085c51d19be0134030810b087e53b208bc0e319c5042e2d185a10a06147466f843f083101860a58c4902a230c407b8157198205646738061028e2fa42d185a10b3e4f04047932d0a06136c27a8cdf28da336a00ac49100290426016909c80870b1c7a24041864a010c51a8627008227ac0848173021600ac4fe84fb1449042e0208117000a042c0b9804113d65c2485d8843064a215c51a4117870a0c9204ac173064a01044f589d7012a010c1ca81072a7e4dbc5184095812a0d34084804113d60c94085818102ce0e141d0811682cf025450c8a250ae601041a681810216041c4eb82c52ce5042e0208a888213275c51a8a390c8201044f583250d32307a083c04113d605cc4e082d3064a1a340218abb146a189c1cf81068083275c02080950212263c1928a350086059c51c8007162e209415e83a710861e94abc83de8083010424283250086042c505868b0212263c4eb8a35113a228458b817315720ae432287a3086611240718337066a2b22020c1a5144a010c0858a0b0212263c1928a350c4e27f4baf845914722c5c496894b00820a640b483c304f5069651283250212263c4e08fd110861e9441e89d705a2010c54f810b14161a2c51a86ad099249cc51981671472194cb048005057a0e9cae8410b8212263c19284cf0d0e27040858d6707e625042048a3082170c9408484cf0d0e27040218a9f0d7219d416789d7146a189c08581a482cf04244c780171469042651a832502ce28e40e3922f0211071e0b38a39146a0c940848167147228d432089d70d320e6c86888490dfe0c948ec8e0082cf275c51a832502ce0e6c1e181732d8627048ec95831462075c5198653038e0cf42e995390435071e35c838705c201543544097812e12a20b3c325245e27044eb82ab1469058e30f81b307dd04be001814e80331adc91780192b05042607389c081f3005c4c440e7a68e20dc80c8051aace190436a832702e60eb494d8163085d005e00b88490391005e4988059002e014440d90190419014602c8167000a0d3402c80170c520af411d81df02e61c1c4e990a913f20eb41b688150412145200bc1c702ce016404a96d7109a21243b687d10f26090c10c8017117e039c4f9401780b2059c04a8629057a1a5c2b280512dae21343b687d110921e4c25a826904be005c05182fe802f01640b380950d2e5b5c426876d0fa221243c9884b0faa1ec412f8641272a005c09783a306e6093407c90b706ee138a051c36f0d92042405196cb02e5005e43f805902ce025431482bd0d2e159402896d7109a1db43e888490f26132c878884b0faa12ec13f844904be4e54097910d105a15340e680f508be05d40b98747002e0db210cc24300b2059c04a96d7109243c442587d5109a42a43b68629057a1a5c2b28051096a09fc12f86410daa05cc17f83ad04960db448a91312baa1bd498f826f06de08b49ca8219209a20b40e685c708ba0a02121c05902ce0254b6b88490f2621343e890a90eda18a415e86970aca01440e3824302e509a644580e713c5090e02c8167012a12d431482bd04be190436a83ad049644c4aea82ff263e039c37a826f04da0dbc1be81e50d6a26fc02d8317063a4e543c541c980b20c520e3c05906461e820b3c0590c820ebc0b387a1203215ba0b3c05902ce071c5108939077d) (q (ReplayFast.packedGroup 6 0x1ff205cc041017226e44df855d138e1ff42c386f3139202ec31381230ca6251447f89ba8177161c88589b702e621c443a83b7138d02e6a2386f3137e52fc1cd89c90056001405c89b7008205cc43489b4817300ac95189c513920c043db839901320b1c0b989b52a920844a6340a78b1e066a050c2c7001602660b9809b0195025631d8098811f1acc47b408d80de259a045c67d0405022612f88f4810f1ae447e40818d7204aa03fc18b010101f635a88f080f70554adb40718d3a1e02032c4c90e650186358808c8097012c06e40578d72254a01dc1f1000900e64e689df06f6260a01ac2f3192500b609e814309ae040445b401d8456007433a83e70429005601c803b1f9600d47e0802d1c4a005473f8057031203c40718597193d015e01d8fcb1f82005473f8197024900ee02b80351f82005473f802d1c4a03c40a4803700c20624b9894fd23be002c24f81111f721cc401d840480c3015c01a80151cfe00b4712878f000a06cc0304057806a3f0429780151cfe00b47128ead03164c946c8878f0e561a7c8ac874300ae373c00281bb00c303147d840578316038c648819f014e4bda023c1cb008100d626d8034807708dc7e6402d805a3f242798039a3720102016c02d19f21f3a01acfc92312155a016ccf91121005601d8095002a3f2c0168fc50b2a0102016c53d002a3f2c01a80391f8233e4338851d1f72062421d802d0ea500d60b08cf902ae05447c0808f1c4900b60168035069a00ee00a8fcb0073165c7e04035805a00547e580350ad6001201ac0151f9625cc0c8908f1d5900b600a8fcb0d4614747dc84891f81005600a91b9008e33e45318161008e33e4081813f11990056023803500c23ee400a97471d5a01ec01c802d1b9e015c0a8803a80af07443a5915900e100e602380152e8e3ab403d8a7b1f6200d47e2815903a21d2c8ac80391b9e022c3e094871e7a3c1c122939f2cb500e60db8004802b01847dc8047006a3e040ab80651f8a00e403e849f036e321c98895591f6a587c7e08d71002a015c06f407d80ca3f1401c8047006a308c9e0801480cb3e040ab80611f72011c01a948b1d5a01940e8874b22b200b46e78071a5ee1214adc402d889e06dc84e802d28450196a458ead089e011c0c4818d284604246e7406180c201940c488bc80cb01c47c080651c4a054401a81d10e9e34a47e6407180c2522c75680651c4a054401b8161008e00d403d81d10e961d448ac8fc11f9a32942028a61046e373c1128f071e7a54345e24065808e4f02030c04727823f1421e804d008e00d471280152e8e3ab403d93c505da041a00ac01500c1018e12f82fe80c33f14712803702b253a40c48acb0632041a023c51b0d4500ee9e08e248073111c7e0403581c63f0200dc11f2bbd00567c082391f99004601d8cdb17d203446738011006e30c427a88908023338c071803b19b6005462480610b4600d40088ced0b2e006c61880f103a21d2c3a887b30e6e1ee427f940919be140c031401b80720192008c04700ca06c401a80d119ce338c6758cf5294e30c40088cd70d42006a008c01518921b943e3858f093e140c0088cde806b33d400a8c49032e33b40ca8cd70312011c67185a30b421b943e3858f090a127c2818cdf087610743dd803480c7483424295d919e1011e0328ce3002a31246098193007230c40788047010e018a01cc0d10072339a032cc6100ca0224031cbf70076018c66d4065802a312407a803b19b601242d285a30dee1c5c4328bf700c711cc67540118b461684008404781b200ec66d80151892012403085a50b461be40238739090a122c0988cdf0a064832023c5a50b46474a01dc59f0b4600ec678844507ed00ee01d844519e100ee08b801518920124030879f007601943b08cf10eaa08cc645933318e900e6a538cea806b0054624804900c2062c0c9819518c2304c66b80a119420384032823719e1005601a8cdb007616942d18063031200e4618801519da06dc0dc81ad1826335c630804701aa022c07996af0df21c8c1cf879c802b01c400a8be90b2a339c039c16112a501c600a8063006a336c2d185a10b3e140c09d807119da1654673932d00e501c601c8c3100c600d466d80610b3e146c0d6852319ce318466f84dd01e601fa01cc063031200d466d8be90b4616842cf80f72782140c01c8ced0a3606dc0dc81ad0a3e148c6738c1319ae318466f844301aa022c2d987b50f4e1d8439283f90f82521c26d8ca11916407c33f823c807300542ca8ce728d233aa00ac063002a31840d581ad19ae33b401c8c31278202e4281807119bd00e6031803519b600e4673844300c213740a587610fb6048429a4015806a336c01c8ce70886005461884dd02962b9c9924015806a336c01c8ce70886018c03085a12782140c00a8c13036a335c03e80b9822e4f04281803519b600e4673844300c62fa40d2867b060e006e1e98cc0802b4f04281801b19da00d466d803919ce110c0318189007601845f485a50b46167c02380d5034a0bb400a8cdf0a4219ec186830718ea330411881f2803700d466d803919ce110c03180610b4206dc609801b18624f04281852300fb14e466f87d90f6616ca01cc063006a336c01d806102c201f4a5a8c61017233b40db8c13008e035404580388173058403e94b518c2050401680630312) (ReplayFast.packedGroup 6 0xe049ca8a2c802315540088a2d131a18bc01c8a2f0082209441f87d1145601764c682bd03be072c4fd806f0009004602f803913c2017c01c80110686020c02d86b900ba266433a8a230d3e132c46188c70d6201044128837222e4ff441691c908be11745208689123e1c4c16d81cb2d5d017e04180110686016c3438081044e0b1c04c80a100be0dbc1b2822115060f0c37291eb02fe025c002405f8aaa004402e83430106016c34384c502e6010402f8089049618bc04c84ef25ba4e1c41f876d04d6079418d832f25ba210c3d281cb249e02344e74089932a262c31388cb0626261a041c05d0052020c4c182ab1329020e02e802901063f4442187a50662580c0b94083810601740148fd1107e1f44317804113ba0af40ef89cf03960232041c555073201743db86f500290176008805d0aaa00e4526919f0732265c044802900824e9c1e1808314064eecad58a49040a28fc25a81e91dbd01762aa89970072293400883430082016c02f8a4914420af432d805d274e280c16496ac80bb15548cf40118aaa017401c8a4d0022280c037919e802315540ec855500ba265c0088629149100464f989df08b205cc32885e9072a004202ec0bb00ba01042aa80bf019602e44c389950c4e034433481d9270d03460a68172817314f41bd80b9000a161c1ca82c701320a4a065c0bb00ba1ac401c80412f162664502862f049a1164525864325ba169c9c340bf817601740208555026a132c05f883f106e1db43e8911703ba20b44c386010bde17dc22f837b110e222c4c381cd2dd6280415e890d21ce433cab5823309724c5a05fc1d925ba215c4ca40bb80ba00e42aa898513ea278c05d813511ca5ab205dc4590d6e261426d8503099e22dc0c3805b07063f441cb883f002213640b940b9849a0dec2b0816f20be07141a787eb0cd6210449f405d8072472455f805d1332261403780bf0009017605c89cd0aaa010401c91c901761a2405c837b127e20dc88b904b038a001402e89e0817729044f68c5100de0934002856102de417cb0340b9a39200e402080b9148227b40378265000902e601c80410aaa07648cb883720961ffc18989f48073010401c80b90176032c06c89850c5e472406889ec81b3032c05d8041017203648e48abf01a2264206cd1c9008202e405d80cb0c5e03442af869901b2286c1c080b681b3133c34380290d1a2fc451e40d18d120ef44a140cb81761a6405c80390daa27a44c680cb0ab20fd48e484cf0a7a289c343813701fa00a2065c0cb0702424a065c641145502ee4c1801713b902e62aa8997002e292201cc0410aaa00e45168997017202ec61c88490f2654bc4ef40bb8aaa00e42f940b98aaa562201cc3430aaa00e40ec83b505ae1a644844039868615544c1803903ed02de34b84cb243620dc36185eb0bde47f2014c0b9139626fc01489b9008202dc4dd8803208d02de01489b9137e02e44e589c701c65d7c4e4408581762724042855501b9021601489b9137e02e44e589bb2c52271c3f5884f00a101fe4df8029137202e44e5807f13925d7c4e3407f8172272c1d68029137226fc0ad96ff2152212487896292a3a05a4001812f000a02dc4c04029937e02e44e5887110ea01042af80d9137a1a5c265921b0fe600a404289bb0a62037c2cd843b0396073c0e681730c9e0eb4b16965523fa30ec425845f08ba1f5c3c2910d01ea05d4b5787470e761c3c03f820b066a0b6464e40858172272c4df80410abe03644de84cb01961a5c90d88370aaa272491880d0805302e44e589bf008200a415889c88053010405c89cb137e157c06c89bd0996032c2aa89bb01be10340b98029109a42a432791fd0bf6212c4da808f1a22483c4e289c70422021206fc5310d2e157c82685710fa617dcb4d40d9808226fc05c89cb01b2161400280df01ca26dc0c083bb01662722072c0410172272c4df855f01ca272407786690cde2fc44e340ef81be03944e486b90172272c33a82cf136a1a6448f80d081cb037c071c5550195037e06c8585000a010405c89cb137e032c4dd855709920d444db83af15d205a40a78981002e271a06cc0410622036406f92a31389037e05c89cb137e01042af912510961e144da8699024e037c16b83b5065a08440b940df8172272c4df80410abe449442490f110961e144da8127031221c443a86990abe05cc1de8211065a19dc16d82d90586312a06cc0410172272c4df855f2546271434a9125109e1c144da80d9081a14ac297859b094e02d40b983bd1a5a084481e865d138d0366892884d1012076c0b940cb808202e44e58803138e02e44e580cb136e03744e489bf0abe5b4406c8bf081bb271c05c89cb002e5acc4c040cb938e02e44e580bb1392014400b884913021e4c31c86d306de032a05dc9c7008202ec34580d98d1203444dd40bb937e02e44e5855f01750356028877926e1032e0b9918d136902ee4018bf0817326fc015c0bb0de600ac05d86f3139201044e380cb137602e44de89b9150e1a24068d1c91385032e05d8041017226f437989c713921d944dc802b80561ff2062c839002902ee3fe80bb2db226e205dc041136a05cc05c89bd0ac6271c25a8643018a271405d8459137d03160b989c710e221d489b83c3136e0aec1db800b139213040d340bb8826201c38140b9808202e44e3880f0b0e)))) (q (q (ReplayFast.packedGroup 6 0x2b408088fb2eb1048e0a0801b078d00de07981410036007408084fd01161ad419980290d0a14a48d4891900ea4a9c35083c700ea14fc01a9333006e09045e28728806f173c02082290a0637640778ded039e00fc4298331089200da079c1410036007408084fd016200a4020808b0c7204ec09c93cb0372146c07986a30d92187a079d4a303c2479c01a40b18282006c00e81010052022c3428123016203ca081c3c7006902c6081808b0282006c00e80b10201040e206801d02020504056801b0052022c09d94a3028e4d6427e871d0082043420d9115109a21243e190f10f260bc464181370c02124c25a81031421051e00e81230aaa23aa056c01d020216140918141003600a40458685015a03ce292852d00ea04ec95394a309fa0f1c3508034815b00740a081010b0a006c04580ad01631ad41998c40815b109408085850282006c045801d0c721ad409d828f06660f1c24c81c2803707acb5985550202022c0a5824f05ce0ba41c58257003a02b4a9d8401003502b600e82570716022c17482e72d6604040a5817b040203cc064824f06c205a4056814700821a1423980b107e210340a681fb250209c420a891b057d0536086810300a22124878928f13aa28a451383a91065052e056808b2d660b9c174838b04ae007431c8201048e196405780f3847e03cc239953a815f02bc651829d05360904a0b40ad81160b9c174838b04ae040431c85850159051e04582e705d20e2c12b81010c72156438e80ad83f218340a383690296128465180ac82971a1429681b5094d051e17382e902f6093c133842504f2129a059c6b502e202cc489408b81160506152807511ad022e35a8675003a0404014808b14121a4c515801d00521ad42fa84c5145e1abc02889d5109621241d483310d320b443c285e10c460ca44f48a270412014c62d81408117007401486b5011604342fa8a4b02ee27d41c5805311e607d40a0c17b0429022e00e802900821ad42af808b09fa30ec09f87eb082e28444f2864113a242dc2fa8601098a152a09fc4c90082157c61d86df18721fac424854b0f26180464189cc81170e2c91c80c912be014e12b8052805f01045158c4b14950076080838d0d6a009c03d802f08ca118c00e407bab0605ec142402f80f60102013c02f004e007203dc38d0d6a01ec354853d112204a203dd51f0de601ec1e384fd2a3e1a842c2806680f704fc35a838d287e15540a4951f0de60bb431c825f09fa0f1c0a0814b028e088c32c8921011603f41828fab1faa389c7848eaf1dca01ec990945e82971a84094414985c60f9a0a3d43f0aaa05049b7838d0c721ad4094833d0436174c2ea842908464f2400e8259015e4edc7674141871a1ad43c5803e827f04fca8f86f3287e155438e8a2b149627c45008a11074611dc8c9413f896a278c25a951f0de650fc2aa936f026f27ec50289f7139e331c4ff4133849a0dcc3598643096a0af48678629103a1e4c3b4877724760d24ab5845708b60b7c16e95e510c9042e50f810b144504c60378a4a8257292c4f8847f142104964fa85b713c102366eb808d1ba612447e7412185ae084432590c8822325748ef83e8818b0e341c58029018a27b442487930221047e379825f0141045e1da952f205e2062089c36f254e2b8a088d45502e5043e16988108217005c4c5410986fa00a2083c05f145d03e607c8a10820728ac4ee892314010406023800481fb0e3409440fba0361b6a07bc69b14f9023eaf7808e80674a2401940f38062085460540bb83b202ea078c62b147903beabd83d107aa3c6a072c199031e366a071d539048d037e11781bf0009037618185f481b300442ab40558d420152004c0091311035e34f91f327f900de01b891681a3363c4b940cb89b6000a062c051147902fe1d1898481770e5400a40b987260312052c1730b560e944f0409b94ce04ca04bc2e1041e2962047c62708b2190c2ae8309096a077cb5684950926166c11b80d7087e11e2046c48d09123742044ce3705ea3e7a041c25701f5020652689f3108e277a01ec03d1716156c5c2403d8ac615745d84039973e2e5ca9f8b46801b167c34882d12e8500264ca8009133200e40408041001a261c8e4899101060fcc044803d132d02264c886890b6a1ef4b8e80a48107261c0208039002202244cb86892da62a1c297920513150036008835d00122664037800500821adc01c8011132202244cb9231010620dc05291172a664a8c21084271316074c9fe880b02d2087484e800c8113002401e89988107081c4c88999008248c42da883f106e0fcc3e89117021e48144c5882d0bee026c33040818012266401c80410ac21574002806f130d002601c80090abe0102004d1c9132200244cb8689132a32bc5f84009802218dc9ca836f239226440048665010100260088039132a18dc9ca91c9001226442cf8995272a18dc35a803900220104028884b010648f402e8985051a132c0444083802200a404187f71315020e4c880390996023a004c99106de0024020898b2dae132c4258083011a00a4047c1ff130502364c8859f247a2614044c08f1305020e4c58697132202063358691005248f44c2930b02e5017633a830b11d500e6050898d145618a48e48a2700be28bc3798a2d00721a24377883f0fa20174020405f9456005c4c6403986de) (ReplayFast.packedGroup 6 0x117c300801f0202062434b86db109a42a43eb8001006e447c022850d01ea012c1a1817502e602643a48a570e4e3242025d3d7002500de02085310063000400880f8805f004c000805e802701040098a2f005e1bcc4078a2a805f004c517802f00020b1a017c6e5000226340b281728027004c01083c70a0601042ad8001133205cc15b8169005e0b1c08081891496132c1a1800313c2136c29884cd097612d401881b90376012c35080370d920e247928331010900de9ad8036809736e424d8e66806f00041638173056e1ad459f86a11122086c0948109236900c67b48f6d0d421b243f1402f8002054a009c4cb0082156c000854d0fda42ec0098021133248ec4fa402180021bcc0504013802600761e181008027132c0b9802f099601042ad854d0fd21db4281800101320b1c00980c9003a006c4cc80a101464e5200ec001015600447b6401380020b1c04c84cb0082156c2a687e921521db42818531003a0d5c00980ab1ed218dc01086ce803b000416380991d463a84003899900c61b2435087f88027121402085310ab60d5c1b08013003701bc08040138c8a000404c82c700821ad44cc81cb00c644c41258005263e55ac0d9810900aa3da2000c01b003a00040b480370716012c02081730026014c9ca80c90a62131c01780ef00620f340d981af00ca28bc9fe84cd0fce12d43ea8061140901964a496d711ce212c4fd87d500c3413c2534031803a014c01b800102d2006c020801307164e5406484c7005e05cc02582570c7248bcafd807f059e041434980311292239c2dc89fb023a28a2018c0370716006c00e80310082004c0299395019205cc917807f0d2657ec167800102d2131c2988a2f13c21ac419880d7198a1a846804053803a0292009ca23143e004c129404b803600741fa4037803a006c1fa801b000206041a68169003a04d40b9882b006e012c2658c4b27fa130c4f0404b945e06844ea403793ea25244f44031800205a400e801b2a3e4ad408983f5005204d40b980312caa20ac265810f13e900c651780cf13d1000600e8067078e012c0208001003a006c1fa80370b1605cc94d884b0f0a163c12b8053000601f416787070d260184514889913a9000600e801b006e162c033804b05da18e435a80650da602542aa8461021a0f1c00081f500a60ba424e868504fa00c2032c01d0036163c2c5838b0262021c0b9403780ca00dc5d9804080cb019c1cd8041003a006c02583f5006e01cc02982cf00da1abc38386db00ca000c08040659092019450b89d50a62131c69796ce80db01cc02982e907164d6cb59825700da010400e801b00960bb41fa80370c72288c08080cb000604340578531250200c41608401123501ce033839b00da010400e801b00960fd401b813500e60dc405385311f861b2480440a7809600dc03680670082029c1f7801d0aaa2852053c39b00e6006c00e83f5019e05ca039c01b026a00744f489f5099603cc09f89ed13ca10242aa850080cf00dc47780730082007427e806680e723bc0258073024e05cc00d8135003a0fd441580ad010e1a5c36d80cf10961e1495689cc810f0aec00e812480e7007400d858b0b1e23bc02583f50c721ad40de80b5119e05cc124882b015a0aeca68877321521e4c4269455253627d2036c06d0c721b4c02582ed0aaa244a036c38b00960bb435a806d0fe2150a036c01d0716010401b86c900da13f430f404b809600a2036c01d078d012e02580370d51012e128801b2b060e3401b801d0d6a0cf419f878b029213f453180730b1e162c04a8461078e086c0de84a3093e030c0368437009609541fe8452809700dc145804104be1ad413a8291010e16647858f431ae6012c75840879f560f6c7a04073803a0f1c0e0801d0036029c0024037806e1a840398087005250fc27980fc810f02c40f2801b010e0e2c09a801d01de031433484cb145e27a408d833113a90316043838b00e6040c8e480c48207006c09a80ef01e6175cb09817281e7010400e89e913ea07fc4e640ef803a1a5c68b40c5803a031452040b1810e0e2c01b86b505da2464350801d02e620ac05680b105760f1c52740b1810e01cc00d801d050e02c411a858a815b006c00e83f5015902c6043801d071605cc41580370d6a0bb448c86a100360fd41e382ee810f007404380370d4201cc31c86d309e205cc41593cd0d6a139c2fa82ed123202c40818241266d02c600e80370d42021c1e3808b81de0f641e98a52810f01cc26d801d025d01ce00d9051167e0b2c01b86a10d6a224407e8029003600741fa80730fc64f74384407380361ad44488639003a021c36996b3026a0dbc095801d0036162c2c780370d421ad40b984fd00e60f1c15d81bd11a2293a043c2ed00362cfc01b86a10d92022c043935b212e11cca67408b82e6006c00e83f5011602b652580cf13e1022e0b9801d057613f41e38f2d07b203ba01bc01d0036547c95a8113005204d401b9051167e0b2c095829502e500dea8f92b50aaa150a00ec173003600dc003819d065e010444180290de6203c2ac917b03d604d415286b52a560aec4f489e50016132c2988277099a007417d40378de645ec441802903d6010451589f11422072c00296d9140218240b9401d8cae046200dc0ad0162050401b8c3d0d52048c04580f30036007466e86b50666)) (q (ReplayFast.packedGroup 6 0x2622004c047000a000c1c0837f010a02641e1825704b609744c68999050a262cb128008813348bc00082c710b101fe30c848280db49c4020405da1e21bfcb6081dc809f377c2cc8ddc8023189c31280308007000c03e8041003600440388fa7013205cc02f82bb00ba01fc037806100d612d422c81330b6e013c036809d0051026600d816a809f167c31284e08007010400d800300be203c0278081800e1a8a027c01b0b0e05aa001c0110132006c035801b0082014c00883a305ae020434b85650db6212c3c2800300be013c25a80610d4a4dbc1978031193a0824a488063125e05ca027c3a30d2e159436d884d009e01849b780310b3e18942438172813b4dbc018404f85ae0e8c36d884b0f0a21343e886a5065e32749b782090062524402780628103006c035801b00a600440b5813500be014442690a9013a1a9c0b983c701020be40b480b50e51027600d805300220e8c0b5818905ae04d402f864105da0cbc4948b81078e342471683070cea1e2a00dc01b0081019e31380f08037006c03380110c4e035446188c7076e05ca033c10100de189c008837510ae20fc85487d102e60aec53c81df110d006e4ee801100360044033800500de2804515855d02e60dd48c684fb2c1a1e643f58c9480cf00441ba81851455006e52582b11455004e4c6809d13f500460208011015e006c4fa401193c6019c4f88627096a00444f296f102da20fa008c0af13ea27c4033862713c627a400886690d1a1a249c3802913da40d4009401180220302057c0af13d227c405891c913d902c6033855f0d1207b45f840af80ce27940f6821e815b4ffc4b9403380663b3a055c0e502b9009e35c8387004d029e1c3802880eb01d4351403d807a2f0c4698bb4807300e457540a587720342000c00101b102060008080814700041514039800200e204cc0010171025e0008924812b0004474408b80022c5a043c0012bd101fe00088ba80fb000437a407380022bda038c001145901b6000899680d700044ef406980022882033c00113e501960008a1280c7000452240618002280a02fc0011491017600088be80b300042ab405380022932026c00116e5012e0008b928093000457f404580022e72021c00115d900de0008be28063000451f402d846e179a00fc02d297e01dc066401380020762008d667107e1f443e186270aba12d49d582a10ce6243a001c0bb0003004400180011329004600886f30022004c020880f002f161c08040138006004c000898a8023000c00980011316000c000898d0082000c00080090022000c0008017017e30e44c2855f099230ec3f5854b0c0257bc4c385f710961e1442690a913061a64b2b90b70d1e26441098993024205ca00bc0030002260c1f5802907120a5a008c00300022662001c017003e004c00086b50082000c5038a090192279450a86f32dd246244fb838f14ba157406e89d1098a1ffc3cd913e8007047c0088017003e004c0008a230062000c4fa4031802200041a1838f2729004600b801300021ad40188a23002201749ca40318026011402084cf0eae1a1c0fe82fd2d7d005e00b8043009200a402086d5006e00c2021c0490086005c00f8001000700449ca84cf11d6200400180b280931b5400980010215005e0218013002e011609a83892729005e00b81fd025a010e020801f00022824064855f13ca558408b89d0803f010c020801f0de600c400980010216040402280590abe27c41b9811713b901160c48a4b13ea18a415e824d06e60b3427e89e105661e5c3b690a92ad64c7c17c81728087010c009801f00021bcc0858031008204040228389012e0a5c54d82c700410116009801f00021bcc08580310082136c0148109008a292c08689e10c520af41668a0519b205cc0388a468087004c00f80010de6042c018804109b61ad403a88910d4204a40148043008b016429d40438026007c00086f302161ad426d889100ea1a8409481090052292c4f082bd06620b1c78d403780b212ac4f840318002041a017c3a916990086034859500d5004e00f86f3014a00040098021020d004e00f86f30082004c000802f006e14c401880430002026201bc02f0d2e01042ad8c3b0fae004c000911f024e00dc00480f9272a0dbc04c80170db62134854800101f60cbc0b982c70c9e45dc30589dc806f1a5c020855b0db621348548c3b0fd6004c0008ae9105a05a40808601037a05cc04c9298805f007c00980011496266415e802f058e3d147a186c90d42022a017c0010082004c2978531142a004430f401f80020282009c041005e004c61d87eb0fae1a5c2b280010db62134854801f006e265400486410c6e4a3c473910d105a1b4c0e681cf0c020dbc0b9809929a20ab45db80fa806f004c01784cb008230ec3f586970aca1b6c00f80490202062442487930fae00dc00b86370da60dbc68d804d0a624a3c826910d2c5220b402281cf01ea180422e845f009610ec1a1923d228a5abc0b9808513ba079c10582d503a9013600f8013008218dc369836f0d2e159436d88490f26013402583570229012e3008017009627c2026c013008200bc61d87eb002e007c31b86d306de040434b85650db621243c993b502d2000c4f8824d009744a44ee40498002218c00b88b2806f01340248510803f00bc02080130aca30ec3f584cb0a96) (q (ReplayFast.packedGroup 6 0x244f08015104e029a004c0070006001400480a0800f001c0018001000a028412b81730d72014c02882bb109a1f4431d800b00c6421c25b80610022077c020400b80060004029805110961e140358005014205cc4978899006247640144007800a01d400380050029001e003807100a601042af800500a22124878975700ca0164af7810120221614030400981ce029c00a4005800a000a003c0010005001603e800182e6010400082c7000e560c260800d0016095c95c801b00121b8c007836b05121884002400f85ce0ba4123400980124b5a002c0052b061ae400786e50dc6037c30786710286080401983ee801f021c4d582e90279003600082c7000e560c00d83c325ae1304004ca650d51001e00082c704ae002c15a801b001201bc1e1804102f248bc014800f0dc2161c0098a591c7e091c0f1800704120164015903300e201a400b803100d61ac4265869f0019001e00082b5058e00240378041078648bc007801b0b0e001c0b1802b002f0e9403540138012003c00586e100020b1c0bc82e7048d003e000800900de01041e192b9058e006cb50800f06b6009c02b400f8de2095c35c836514ca0a1c1f7807f00b10026000800b25720b1c00d94fd00121b94371835706c244f4009800f004625ca007c3ef001e001a009c2570d72085c31d80e3277254e400c8855260d003e35c867500b2008c00240098002002ca7e82c700124ae4144800f227a00e402c803a801f1b844a780792ab9002600092b900161ae4163922f0d0653f412b8365227a130417480090dc2557413a80050756005a004c2c70036009c00380a5000a00b4014400180360aec00586b90002002400986e50126003c34092ca80270024000818900161ae405e84a926ca477ca35835706c202a404180a30116015401040098002062435c80090ce20084020400980161b94370800103121ae42ff88bd001202ac84780ff008255749918f670c0e01642388d668013007c0a1814500ee0092000c01d0202006c03783c3008200bc9178687098a189c0008f450012004c1d29387139d00be020806f003600ae0148627268e20fc3e881df104e273a00ec00500820f0c037801b00d60e94afa806080170074005401ba50a00ac080802f009601bc00d84cf0b0e582434386531201006e00d805e805f28ac021805f005e282c5d6855f169600d41fd8849220e2bba017c02b020200bc52584cf0d0e14f402084cf1456017c004806d05620b948c38b62805f00ac0808a4b005214f401b84cf005e017a01bca2b00be17ac2f7862b008a011c02480090abe49a41fd88371092445c17586d6805f1a340208a2b00be157c87a86bd106e40648928a43230e2802015c0ad00be0d34001802f078628ac037803d0012012c01f86c3106e445c01b816904c21a1c515805f0056287c1908a00807f00bc1e1806f009a48bc8e4803e809b017c8e48abe8097010c508402f94960d3451582a900be00bc00480b6805f0d3451582a900be00bc02d404980862eb48e48be0808f010c59391c91659011602f862b23922f3a021c05f0012010c080805f00821a2c3608837222e01bc30e8a2a8087017c34586c1106e406402080430b3a292a021ca4b0abe12f201fc05f00ce021450f804114021a34515895900bd00de2a791f708b22e1201ac00900bd00ce33a8058804f1bb402786a1004e00fc02080ed07a6165c7d640278dda013ca5f86f10066011c002916b0d4200d43bd8009007e025401b922f26de012404b804b004e01140eb8042809702341e7899a8093012c024804d073e023201bc6ed0d6e1a843bd94bf006e2364020800900e200a402c80610aba0222019d3970065013e02083ef0d6e1dec01a94bf00b200deb62867511fe03fc79f8d9e806700cc0748ece806b0d54001402d9cee0bd46c14017806a0c7c014400b805a005c37586570c7a017400592b9058e01cc355803701d6287c12f807b03120d345358845009e034c25a83d1030601a203dc00502224ac404d4073805a005c0038a1e80bb00b400b86eb0cae17240168017143e00b400b82bb00e62bcc48189070c4e0024578805d10ae1efc3fa881d00f620da01bc0e90d5500b63519137002e1bac32b8eb3000e14bc0168081006e023c2098fd301ee56fa047cb47074a498201bd2530d4900b63758657226e005c3518007173600dc0208009005a2f1c01b88cb0c5647245ed402d92aa3acc4559051167e0b2c83e800b01c20f540e6802d1fd1020600b80810dd6195c89b8b0715d62bec95280f680f7445c0474017802e1bb2012c025018d01160048044802b002400a406d8012157c1fd82b110925d4202dc00907f60eca01cc6f10d6e1a04302809f000a0624a9c818114a200e437886050c2a184c340817f012211f427684090d0e2004a9d8000807301f40c4818101b623e446a875c804f00e45b1400980060dfc0428047000a05cc04c83c3013a47640048a2f13aa289cba791068013000c1bf8085008e001404e802723b20dbc04c83c306ea016c004836b02d201b45118a4100824ff4857923080db000c1bf8085008e001404e802701320dbc1ba805b00120dac0b4839b0e0e01b2013c02700f502761b7800306fe02140238005070202641e1837500b600241b58169073605cc35c898d1306266434c96232caa21244c589370cea) (ReplayFast.packedGroup 0 0xd8005000600040b980a1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36270 : (runProg 6 (evenMask 217) (s36270,get4 s36270 0) p36270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h104 h109 h112 h116 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R (R (R Z7838 u46 46) u104 104) u116 116),(R u1 Z4 1)⟩,⟨Z913,(R (R (R Z4855 u14 14) u78 78) u120 120),Z913,Z913⟩,⟨(R u102 Z1744 102),(R Z6014 u46 46),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2735 53),(R Z7094 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3994 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R Z5035 u109 109),Z1113,Z1113⟩,⟨(R u102 Z1975 102),(R Z6386 u46 46),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u121 Z2942 121),(R Z7259 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,(R (R Z5299 u87 87) u120 120),Z1312,Z1312⟩,⟨(R Z2188 u122 122),Z6581,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3333,Z7585,Z3333,Z3333⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4752 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1515 32),(R Z5717 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2426,(R (R Z6883 u64 64) u116 116),Z2426,Z2426⟩,⟨Z3572,(R Z7696 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4874 u14 14) u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1797,(R Z6094 u116 116),Z1797,Z1797⟩,⟨(R u117 Z2752 117),(R Z7131 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,(R (R (R Z4023 u14 14) u78 78) u112 112),Z225,Z225⟩,⟨Z1132,Z5086,Z1132,Z1132⟩,⟨Z2022,Z6453,Z2022,Z2022⟩,⟨(R u124 Z3097 124),Z7338,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z490,(R Z4334 u91 91),Z490,Z490⟩,⟨Z1346,Z5368,Z1346,Z1346⟩,⟨Z2230,(R Z6650 u64 64),Z2230,Z2230⟩,⟨Z3382,(R Z7637 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z717,(R (R (R Z4773 u14 14) u78 78) u87 87),Z717,Z717⟩,⟨(R u32 Z1556 32),(R Z5749 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6926 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3614,(R (R Z7728 u46 46) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4893 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z6162 u116 116),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),Z7177,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z307,(R (R Z4044 u14 14) u78 78),Z307,Z307⟩,⟨(R u32 Z1202 32),(R Z5183 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2055,Z6493,Z2055,Z2055⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7394 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4596 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5427 u91 91) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2278 124),(R Z6706 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3430,(R Z7654 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4792 u14 14) u78 78) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1573,(R (R Z5817 u109 109) u112 112),Z1573,Z1573⟩,⟨(R Z2611 u122 122),Z6985,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3683,(R (R Z7758 u64 64) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3976 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R (R Z4959 u91 91) u112 112),Z1087,Z1087⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6253,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R Z2881 u64 64),Z7229,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4104,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1268 121),(R (R Z5231 u87 87) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),Z6542,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3245,(R Z7529 u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4733 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,(R Z5535 u112 112),Z1485,Z1485⟩,⟨Z2405,Z6826,Z2405,Z2405⟩,⟨Z3498,(R Z7675 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5859 u120 120),Z1659,Z1659⟩,⟨Z2678,(R Z7031 u46 46),Z2678,Z2678⟩,⟨Z3732,(R Z7790 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R Z7843 u46 46),(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z4860 u14 14) u78 78) u109 109),Z917,Z917⟩,⟨(R u102 Z1755 102),Z6038,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2739 117),Z7109,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4006 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R Z5041 u112 112),Z1117,Z1117⟩,⟨Z1982,Z6406,Z1982,Z1982⟩,⟨(R u57 Z2951 57),(R (R Z7279 u46 46) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R (R Z4222 u87 87) u109 109),Z436,Z436⟩,⟨Z1319,(R Z5305 u87 87),Z1319,Z1319⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,⟨Z3341,(R Z7599 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4758 u14 14) u78 78),Z705,Z705⟩,⟨Z1533,(R (R Z5725 u109 109) u112 112),Z1533,Z1533⟩,⟨Z2447,Z6901,Z2447,Z2447⟩,⟨Z3579,(R Z7703 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z6114,Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z7142,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z4028 u14 14) u78 78),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1146,(R Z5100 u91 91),Z1146,Z1146⟩,⟨(R Z2026 u104 104),Z6458,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z7343,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨Z503,(R (R Z4354 u91 91) u120 120),Z503,Z503⟩,⟨Z1363,(R (R Z5393 u109 109) u120 120),Z1363,Z1363⟩,⟨(R Z2239 u123 123),(R (R Z6666 u104 104) u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3390,(R Z7641 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z742,(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),Z742,Z742⟩,⟨(R u32 Z1560 32),(R Z5779 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,(R (R Z7732 u64 64) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z6193,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),Z7185,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,(R (R Z4048 u14 14) u78 78),Z329,Z329⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5189 u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3200,Z7502,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4658 u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R Z5462 u91 91),Z1469,Z1469⟩,⟨Z2308,Z6740,Z2308,Z2308⟩,⟨Z3446,(R Z7658 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4797 u14 14) u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5833 u109 109) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2634,(R Z6990 u116 116),Z2634,Z2634⟩,⟨Z3690,(R (R Z7765 u46 46) u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3981 u14 14) u78 78) u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1097,Z4968,Z1097,Z1097⟩,⟨(R u117 Z1913 117),(R Z6270 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2917 57),(R Z7234 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4122 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5261 u87 87) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6550,Z2164,Z2164⟩,⟨(R Z3258 u123 123),(R (R Z7556 u64 64) u104 104),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z599,(R (R Z4737 u14 14) u78 78),Z599,Z599⟩,⟨Z1497,(R Z5555 u120 120),Z1497,Z1497⟩,⟨Z2409,(R Z6835 u46 46),Z2409,Z2409⟩,⟨Z3528,Z7679,Z3528,Z3528⟩⟩,⟨⟨Z882,(R (R (R Z4818 u14 14) u78 78) u109 109),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5914,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u60 60),Z7043,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3738,(R (R Z7796 u64 64) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R (R Z7850 u46 46) u64 64),(R u1 Z15 1)⟩,⟨Z935,(R (R (R Z4864 u14 14) u78 78) u120 120),Z935,Z935⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R u117 Z2743 117),Z7115,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4010 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z5063 u87 87),Z1121,Z1121⟩,⟨Z1995,Z6418,Z1995,Z1995⟩,⟨(R u57 Z2955 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4246 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,(R Z5318 u91 91),Z1326,Z1326⟩,⟨Z2215,(R Z6614 u46 46),Z2215,Z2215⟩,⟨Z3355,(R Z7604 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z709 16),(R (R Z4762 u14 14) u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R Z1548 u96 96),(R (R Z5734 u112 112) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6908,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3589,(R Z7712 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6129,Z1815,Z1815⟩,⟨(R u117 Z2784 117),(R Z7160 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u102 Z270 102),(R (R Z4032 u14 14) u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1154,(R Z5144 u120 120),Z1154,Z1154⟩,⟨Z2035,Z6474,Z2035,Z2035⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7365,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z515,Z4398,Z515,Z515⟩,⟨(R u32 Z1395 32),Z5407,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,⟨Z3417,Z7645,Z3417,Z3417⟩⟩,⟨⟨Z746,(R (R (R Z4782 u14 14) u78 78) u87 87),Z746,Z746⟩,⟨Z1564,(R (R Z5792 u109 109) u120 120),Z1564,Z1564⟩,⟨Z2575,(R Z6967 u46 46),Z2575,Z2575⟩,⟨Z3641,(R Z7740 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z4907,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z6210 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z7204,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5207 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6522,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3207 u122 122),(R Z7511 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4686,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1473,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1473,Z1473⟩,⟨(R Z2320 u46 46),(R Z6804 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3472,(R Z7666 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5841 u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7002,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3710,Z7779,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3985 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R Z5008 u120 120),Z1101,Z1101⟩,⟨(R u102 Z1967 102),Z6350,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u57 Z2922 57),Z7238,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1294,(R (R Z5277 u87 87) u109 109),Z1294,Z1294⟩,⟨Z2173,(R Z6561 u116 116),Z2173,Z2173⟩,⟨(R Z3263 u123 123),Z7567,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z618,(R (R (R Z4743 u14 14) u78 78) u109 109),Z618,Z618⟩,⟨(R u32 Z1501 32),(R (R Z5568 u112 112) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2413,(R Z6847 u64 64),Z2413,Z2413⟩,⟨Z3536,(R (R Z7684 u46 46) u64 64),Z3536,Z3536⟩⟩,⟨⟨Z891,(R (R (R Z4822 u14 14) u78 78) u120 120),Z891,Z891⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨(R u53 Z2725 53),Z7083,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R (R Z7817 u64 64) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,(R (R (R Z4869 u14 14) u78 78) u112 112),Z947,Z947⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R u117 Z2748 117),Z7119,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R Z5071 u87 87),Z1125,Z1125⟩,⟨Z2016,(R Z6434 u46 46),Z2016,Z2016⟩,⟨(R u57 Z3012 57),Z7332,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z470,Z4290,Z470,Z470⟩,⟨(R Z1337 u122 122),(R Z5336 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2220,(R Z6630 u104 104),Z2220,Z2220⟩,⟨Z3373,(R (R Z7632 u64 64) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4767 u14 14) u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5741,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u16 Z2472 16),(R Z6916 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3595,(R Z7720 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z6146 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z302,(R (R (R Z4036 u14 14) u78 78) u120 120),Z302,Z302⟩,⟨Z1186,(R (R Z5174 u112 112) u120 120),Z1186,Z1186⟩,⟨Z2047,(R Z6489 u64 64),Z2047,Z2047⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7385 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z526,Z4520,Z526,Z526⟩,⟨(R u32 Z1405 32),Z5417,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2267 u60 60),(R (R Z6694 u46 46) u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3424,Z7649,Z3424,Z3424⟩⟩,⟨⟨Z750,(R (R Z4788 u14 14) u78 78),Z750,Z750⟩,⟨Z1568,(R Z5803 u120 120),Z1568,Z1568⟩,⟨Z2583,Z6977,Z2583,Z2583⟩,⟨Z3647,(R Z7753 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3958 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z4933 u87 87) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z6238,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7220,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4090 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),(R (R Z5220 u87 87) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u109 109),Z6534,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3233 u64 64),(R Z7518 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4714 u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1478,(R (R Z5499 u91 91) u120 120),Z1478,Z1478⟩,⟨Z2401,Z6821,Z2401,Z2401⟩,⟨Z3489,(R Z7671 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z5849 u112 112) u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2667,(R Z7008 u64 64),Z2667,Z2667⟩,⟨Z3725,(R Z7784 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z5022 u112 112),Z1105,Z1105⟩,⟨(R (R u102 Z1971 102) u104 104),Z6370,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u57 Z2929 57),(R Z7246 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4190 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1305,Z1305⟩,⟨(R Z2183 u122 122),(R Z6568 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3319,(R Z7576 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z637,(R (R (R Z4747 u14 14) u78 78) u120 120),Z637,Z637⟩,⟨Z1507,(R Z5583 u120 120),Z1507,Z1507⟩,⟨Z2417,(R Z6877 u64 64),Z2417,Z2417⟩,⟨Z3543,Z7688,Z3543,Z3543⟩⟩,⟨⟨Z901,(R (R Z4850 u14 14) u78 78),Z901,Z901⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨(R u53 Z2729 53),Z7087,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3762,(R (R Z7832 u64 64) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R (R (R Z7839 u46 46) u64 64) u104 104),(R u1 Z5 1)⟩,⟨Z914,(R (R Z4857 u14 14) u78 78),Z914,Z914⟩,⟨Z1746,(R Z6022 u116 116),Z1746,Z1746⟩,⟨(R u53 Z2736 53),Z7097,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3995 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R Z5036 u112 112),Z1114,Z1114⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6394 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u121 Z2943 121),(R Z7261 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4217 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,(R Z5301 u87 87),Z1315,Z1315⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨Z3335,(R Z7586 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4753 u14 14) u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1518,(R Z5718 u112 112),Z1518,Z1518⟩,⟨Z2444,Z6884,Z2444,Z2444⟩,⟨Z3574,(R Z7699 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4875 u14 14) u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1799,(R Z6098 u64 64),Z1799,Z1799⟩,⟨Z2753,(R Z7135 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z228,(R (R (R Z4024 u14 14) u78 78) u112 112),Z228,Z228⟩,⟨Z1134,Z5087,Z1134,Z1134⟩,⟨Z2023,Z6454,Z2023,Z2023⟩,⟨(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z7339 u46 46),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4342 u91 91) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1347,(R Z5369 u120 120),Z1347,Z1347⟩,⟨Z2233,(R Z6654 u104 104),Z2233,Z2233⟩,⟨Z3384,Z7638,Z3384,Z3384⟩⟩,⟨⟨Z719,(R (R (R Z4774 u14 14) u78 78) u87 87),Z719,Z719⟩,⟨(R u32 Z1557 32),(R (R Z5764 u109 109) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3615,(R (R Z7729 u46 46) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6166 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),Z7179,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z316,(R (R Z4045 u14 14) u78 78),Z316,Z316⟩,⟨Z1205,Z5185,Z1205,Z1205⟩,⟨(R Z2056 u38 38),Z6494,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7395 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4606 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1447,(R Z5430 u91 91),Z1447,Z1447⟩,⟨(R u124 Z2282 124),(R (R Z6710 u64 64) u116 116),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3441,Z7655,Z3441,Z3441⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4793 u14 14) u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1595,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1595,Z1595⟩,⟨Z2613,(R Z6986 u104 104),Z2613,Z2613⟩,⟨Z3684,Z7760,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3977 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z4960 u91 91),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6254,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z2883 u64 64),Z7230,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4106 u120 120),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1270 121),(R Z5234 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z6545 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3246,(R Z7530 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4734 u14 14) u78 78) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1490,(R Z5538 u120 120),Z1490,Z1490⟩,⟨Z2406,(R Z6828 u64 64),Z2406,Z2406⟩,⟨Z3501,(R (R Z7676 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z859,(R (R Z4815 u14 14) u78 78),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5864 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R (R Z7033 u46 46) u64 64),Z2679,Z2679⟩,⟨Z3733,(R Z7791 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R (R Z7845 u46 46) u64 64),(R u1 Z11 1)⟩,⟨Z922,(R (R (R Z4861 u14 14) u78 78) u112 112),Z922,Z922⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u117 Z2740 117),Z7110,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4007 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z5047 u120 120),Z1118,Z1118⟩,⟨Z1984,Z6409,Z1984,Z1984⟩,⟨(R u57 Z2952 57),(R Z7280 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z440,(R (R Z4226 u87 87) u112 112),Z440,Z440⟩,⟨Z1320,(R (R Z5308 u87 87) u120 120),Z1320,Z1320⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4759 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1535,(R (R Z5728 u109 109) u120 120),Z1535,Z1535⟩,⟨(R (R Z2448 u109 109) u112 112),Z6905,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3581,(R Z7704 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨(R u53 Z2758 53),(R Z7143 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z257,(R (R Z4029 u14 14) u78 78),Z257,Z257⟩,⟨Z1150,Z5105,Z1150,Z1150⟩,⟨(R Z2027 u104 104),Z6462,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),Z7353,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨Z509,(R (R Z4356 u91 91) u120 120),Z509,Z509⟩,⟨Z1364,(R Z5401 u112 112),Z1364,Z1364⟩,⟨(R Z2240 u123 123),(R (R Z6670 u64 64) u104 104),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3412,(R Z7642 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z743,(R (R (R Z4778 u14 14) u78 78) u87 87),Z743,Z743⟩,⟨(R u32 Z1561 32),(R Z5784 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6948,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3633,(R Z7735 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6194,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z7186 u116 116),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z330 u87 87),Z4050,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5202 u87 87),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3204,Z7503,Z3204,Z3204⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4666 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1470,(R (R Z5469 u91 91) u120 120),Z1470,Z1470⟩,⟨(R Z2316 u46 46),(R Z6746 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,(R Z7659 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4798 u14 14) u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5834 u109 109) u120 120),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2635,(R Z6995 u104 104),Z2635,Z2635⟩,⟨Z3691,(R Z7767 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z4972 u112 112),Z1098,Z1098⟩,⟨(R u102 Z1955 102),Z6274,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2918 57),Z7235,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4130 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R Z5264 u87 87) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2166,(R Z6553 u46 46),Z2166,Z2166⟩,⟨(R Z3259 u123 123),(R (R Z7562 u46 46) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z612,(R (R Z4740 u14 14) u78 78),Z612,Z612⟩,⟨Z1498,(R (R Z5559 u109 109) u112 112),Z1498,Z1498⟩,⟨Z2410,Z6836,Z2410,Z2410⟩,⟨Z3530,(R Z7681 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z885,(R (R (R Z4819 u14 14) u78 78) u112 112),Z885,Z885⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),Z7048,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3739,(R Z7801 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R (R (R Z7851 u46 46) u64 64) u116 116),(R u1 Z16 1)⟩,⟨Z938,(R (R Z4866 u14 14) u78 78),Z938,Z938⟩,⟨Z1782,Z6061,Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R Z7116 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4011 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R (R Z5066 u87 87) u112 112),Z1122,Z1122⟩,⟨Z1998,Z6422,Z1998,Z1998⟩,⟨(R u57 Z2956 57),(R Z7290 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,(R Z4250 u87 87),Z464,Z464⟩,⟨Z1328,(R (R Z5323 u91 91) u120 120),Z1328,Z1328⟩,⟨Z2216,Z6618,Z2216,Z2216⟩,⟨Z3357,(R (R Z7622 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4763 u14 14) u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5736 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2459,(R Z6911 u104 104),Z2459,Z2459⟩,⟨Z3591,(R Z7714 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u4 Z986 4),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z6130,Z1816,Z1816⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7162 u64 64) u104 104),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4033 u14 14) u78 78) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1155,Z5152,Z1155,Z1155⟩,⟨Z2036,(R Z6478 u46 46),Z2036,Z2036⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7367,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z517,(R Z4406 u120 120),Z517,Z517⟩,⟨Z1396,Z5410,Z1396,Z1396⟩,⟨Z2247,(R Z6682 u116 116),Z2247,Z2247⟩,⟨Z3418,(R Z7646 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z747,(R (R (R Z4783 u14 14) u78 78) u87 87),Z747,Z747⟩,⟨Z1565,(R Z5795 u109 109),Z1565,Z1565⟩,⟨Z2576,Z6972,Z2576,Z2576⟩,⟨Z3642,(R Z7742 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3899,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4914 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6214,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u117 Z2843 117),(R Z7211 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4080,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R Z5208 u87 87) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z6526 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3209 u122 122),Z7512,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R (R Z5492 u91 91) u112 112),Z1474,Z1474⟩,⟨Z2321,(R Z6805 u64 64),Z2321,Z2321⟩,⟨Z3475,(R Z7667 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5842 u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7003 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3718,(R Z7781 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3986 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨(R u102 Z1968 102),Z6358,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2926 57),(R Z7242 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R (R Z5278 u87 87) u112 112),Z1299,Z1299⟩,⟨Z2175,(R Z6562 u116 116),Z2175,Z2175⟩,⟨(R u124 Z3291 124),Z7568,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z619,(R (R (R Z4744 u14 14) u78 78) u112 112),Z619,Z619⟩,⟨(R u32 Z1502 32),(R Z5570 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2414,Z6851,Z2414,Z2414⟩,⟨Z3538,(R Z7685 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z895,(R (R Z4824 u14 14) u78 78),Z895,Z895⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z7084,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3758,(R (R Z7822 u64 64) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4870 u14 14) u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1790,(R Z6078 u104 104),Z1790,Z1790⟩,⟨(R u117 Z2749 117),(R Z7122 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R Z5072 u87 87),Z1126,Z1126⟩,⟨Z2018,(R Z6442 u116 116),Z2018,Z2018⟩,⟨(R u57 Z3013 57),Z7333,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z482,Z4296,Z482,Z482⟩,⟨(R Z1338 u122 122),Z5338,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2222,Z6634,Z2222,Z2222⟩,⟨Z3375,Z7633,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z714 16),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1553,(R Z5743 u120 120),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6920,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,(R (R Z7722 u64 64) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4889 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6150,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7170 u116 116),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z303,(R (R Z4041 u14 14) u78 78),Z303,Z303⟩,⟨(R u32 Z1191 32),(R Z5176 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2050,(R Z6490 u64 64),Z2050,Z2050⟩,⟨Z3158,(R (R Z7387 u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z532,Z4530,Z532,Z532⟩,⟨(R Z1418 u60 60),(R Z5421 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2268 u60 60),(R (R Z6698 u46 46) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3425,(R Z7650 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z751,(R (R Z4789 u14 14) u78 78),Z751,Z751⟩,⟨Z1569,(R Z5807 u120 120),Z1569,Z1569⟩,⟨Z2585,(R Z6978 u46 46),Z2585,Z2585⟩,⟨Z3651,(R Z7754 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3973 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4936 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),Z6242,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2871,(R Z7221 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4092 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1251 57),(R (R Z5221 u87 87) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,Z6537,Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z7520 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4716 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5502 u91 91),Z1479,Z1479⟩,⟨Z2402,(R Z6823 u104 104),Z2402,Z2402⟩,⟨Z3491,(R Z7672 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5853 u120 120),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2670,(R Z7021 u64 64),Z2670,Z2670⟩,⟨Z3726,(R (R Z7786 u64 64) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1107,Z5028,Z1107,Z1107⟩,⟨(R (R u102 Z1972 102) u104 104),Z6374,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2939 121),(R Z7251 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4194 u87 87) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1307,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1307,Z1307⟩,⟨(R Z2185 u122 122),Z6570,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3321,(R Z7577 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z639,(R (R Z4749 u14 14) u78 78),Z639,Z639⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨Z2418,(R Z6878 u46 46),Z2418,Z2418⟩,⟨Z3550,(R Z7691 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z903,(R (R (R Z4851 u14 14) u78 78) u109 109),Z903,Z903⟩,⟨(R Z1738 u38 38),Z6002,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2731 53),(R Z7089 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3763,(R (R Z7833 u46 46) u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R (R Z7841 u64 64) u104 104),(R u1 Z7 1)⟩,⟨Z915,(R (R Z4858 u14 14) u78 78),Z915,Z915⟩,⟨(R u102 Z1749 102),Z6030,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2737 117),Z7107,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,(R (R Z3996 u14 14) u78 78),Z175,Z175⟩,⟨Z1115,(R (R Z5038 u112 112) u120 120),Z1115,Z1115⟩,⟨Z1977,(R Z6398 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4218 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z5302 u87 87),Z1316,Z1316⟩,⟨Z2194,(R Z6594 u116 116),Z2194,Z2194⟩,⟨Z3337,(R Z7591 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4754 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1525 u14 14),(R Z5721 u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2445,Z6898,Z2445,Z2445⟩,⟨Z3575,Z7700,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z970,Z970⟩,⟨Z1802,(R Z6100 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2754 53),(R Z7136 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4025 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1135,(R Z5092 u91 91),Z1135,Z1135⟩,⟨(R Z2024 u104 104),Z6455,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z7340,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4346 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1349,Z5371,Z1349,Z1349⟩,⟨(R Z2236 u123 123),(R (R Z6658 u46 46) u104 104),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3385,(R Z7639 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z721,(R (R (R Z4775 u14 14) u78 78) u87 87),Z721,Z721⟩,⟨(R u32 Z1558 32),(R (R Z5770 u112 112) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6929,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3619,(R Z7730 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u68 Z1013 68),(R (R Z4896 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z6170,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),(R Z7182 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z322,(R (R Z4046 u14 14) u78 78),Z322,Z322⟩,⟨(R (R Z1229 u87 87) u96 96),Z5186,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨(R Z3183 u46 46),(R (R Z7397 u64 64) u116 116),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4634 u109 109) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1453,(R (R Z5457 u91 91) u112 112),Z1453,Z1453⟩,⟨(R u124 Z2284 124),Z6736,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3443,(R Z7656 u46 46),Z3443,Z3443⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4794 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R Z5822 u109 109) u112 112),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2621,(R Z6988 u46 46),Z2621,Z2621⟩,⟨Z3686,(R Z7762 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3978 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R Z4961 u91 91),Z1090,Z1090⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6262,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2914 57),(R Z7232 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4114,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5259 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2162 u46 46),(R Z6546 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3247,(R Z7533 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4735 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,Z5545,Z1495,Z1495⟩,⟨Z2407,Z6829,Z2407,Z2407⟩,⟨Z3505,(R (R Z7677 u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z864,(R (R Z4816 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u60 60),(R Z7035 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3735,(R (R Z7793 u46 46) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7847 u64 64),(R u1 Z12 1)⟩,⟨Z928,(R (R Z4862 u14 14) u78 78),Z928,Z928⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7112 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4008 u14 14) u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1119,(R Z5052 u120 120),Z1119,Z1119⟩,⟨Z1986,Z6410,Z1986,Z1986⟩,⟨(R u57 Z2953 57),(R (R Z7282 u64 64) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z450,(R Z4230 u87 87),Z450,Z450⟩,⟨Z1322,(R (R Z5309 u87 87) u120 120),Z1322,Z1322⟩,⟨Z2210,(R Z6606 u104 104),Z2210,Z2210⟩,⟨Z3352,(R Z7601 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z707 16),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1544,(R Z5731 u109 109),Z1544,Z1544⟩,⟨(R (R Z2449 u109 109) u112 112),Z6906,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3585,(R Z7706 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z6122,Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R Z7144 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u102 Z258 102),(R (R Z4030 u14 14) u78 78),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1151,(R Z5111 u120 120),Z1151,Z1151⟩,⟨(R Z2028 u104 104),Z6466,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z512,(R Z4362 u91 91),Z512,Z512⟩,⟨Z1367,(R Z5404 u120 120),Z1367,Z1367⟩,⟨(R Z2241 u123 123),(R Z6674 u46 46),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3413,Z7643,Z3413,Z3413⟩⟩,⟨⟨Z744,(R (R (R Z4779 u14 14) u78 78) u87 87),Z744,Z744⟩,⟨(R u32 Z1562 32),(R Z5785 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6957 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4903 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z6202,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z7187 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4054 u87 87),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5204 u87 87) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R Z6510 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3205 u122 122),(R Z7508 u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4678 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R (R Z5477 u91 91) u120 120),Z1471,Z1471⟩,⟨(R Z2318 u46 46),Z6752,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3470,(R Z7661 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5837 u109 109),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2639,Z6998,Z2639,Z2639⟩,⟨Z3692,(R (R Z7768 u64 64) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z3983 u14 14) u78 78) u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1099,(R Z4975 u120 120),Z1099,Z1099⟩,⟨(R u102 Z1957 102),(R Z6278 u46 46),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2920 57),(R Z7236 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z4134,(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1288,(R Z5266 u87 87),Z1288,Z1288⟩,⟨Z2167,Z6557,Z2167,Z2167⟩,⟨(R Z3260 u123 123),(R (R Z7563 u46 46) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z614,(R (R Z4741 u14 14) u78 78),Z614,Z614⟩,⟨Z1499,(R (R Z5562 u109 109) u120 120),Z1499,Z1499⟩,⟨Z2411,(R Z6837 u116 116),Z2411,Z2411⟩,⟨Z3531,(R Z7682 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z887,(R (R Z4820 u14 14) u78 78),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z7050,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3741,(R (R Z7807 u64 64) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R (R Z7852 u64 64) u116 116),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4867 u14 14) u78 78),Z940,Z940⟩,⟨Z1787,Z6062,Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z7117 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4012 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z5067 u87 87),Z1123,Z1123⟩,⟨Z2001,(R Z6426 u104 104),Z2001,Z2001⟩,⟨(R u57 Z3010 57),(R Z7291 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4252 u87 87),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1331,(R Z5325 u91 91),Z1331,Z1331⟩,⟨Z2217,(R Z6622 u116 116),Z2217,Z2217⟩,⟨Z3359,Z7624,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5737 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u16 Z2461 16),(R Z6913 u46 46),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3593,Z7715,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z6138,Z1817,Z1817⟩,⟨(R u117 Z2786 117),Z7164,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z281,(R (R (R Z4034 u14 14) u78 78) u120 120),Z281,Z281⟩,⟨Z1182,(R Z5153 u120 120),Z1182,Z1182⟩,⟨Z2038,Z6482,Z2038,Z2038⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z518,(R Z4408 u120 120),Z518,Z518⟩,⟨(R u32 Z1399 32),(R Z5413 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2264,(R Z6686 u64 64),Z2264,Z2264⟩,⟨Z3420,Z7647,Z3420,Z3420⟩⟩,⟨⟨Z748,(R (R (R Z4784 u14 14) u78 78) u91 91),Z748,Z748⟩,⟨Z1566,(R (R Z5798 u112 112) u120 120),Z1566,Z1566⟩,⟨Z2581,Z6973,Z2581,Z2581⟩,⟨Z3644,(R Z7747 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3930,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4919,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z6218 u46 46),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R Z7213 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4086,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u57 Z1244 57),(R (R Z5212 u87 87) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z6530 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),(R Z4695 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R (R Z5495 u91 91) u120 120),Z1475,Z1475⟩,⟨(R u102 Z2391 102),Z6818,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3479,Z7668,Z3479,Z3479⟩⟩,⟨⟨Z833,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z833,Z833⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5845 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7005 u46 46),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3719,(R Z7782 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3987 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R Z5017 u120 120),Z1103,Z1103⟩,⟨(R u102 Z1969 102),Z6361,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2927 57),(R Z7244 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4174 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,(R (R Z5281 u87 87) u120 120),Z1300,Z1300⟩,⟨Z2177,(R Z6565 u64 64),Z2177,Z2177⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7574 u46 46),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4745 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1504 32),(R Z5573 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2415,(R Z6852 u46 46),Z2415,Z2415⟩,⟨Z3539,(R Z7686 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z897,(R (R Z4825 u14 14) u78 78),Z897,Z897⟩,⟨(R Z1734 u38 38),Z5986,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2727 53),Z7085,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3759,(R (R Z7829 u46 46) u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u87 87),(R (R Z4871 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1791,Z6082,Z1791,Z1791⟩,⟨(R u117 Z2750 117),(R Z7126 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,Z5074,Z1127,Z1127⟩,⟨Z2020,(R Z6446 u64 64),Z2020,Z2020⟩,⟨(R u57 Z3014 57),Z7334,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4298 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1339 u122 122),Z5339,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2224,(R Z6638 u46 46),Z2224,Z2224⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z715 16),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1554 32),Z5745,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,Z6921,Z2507,Z2507⟩,⟨Z3603,Z7724,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z6154 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R (R Z7172 u64 64) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z304,(R (R Z4042 u14 14) u78 78),Z304,Z304⟩,⟨(R u32 Z1197 32),(R Z5177 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2052 u38 38),(R Z6491 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7392 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4566,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u124 Z1435 124),(R (R Z5424 u91 91) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2271 124),(R (R Z6700 u46 46) u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3427,(R Z7651 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4790 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1571,(R Z5812 u120 120),Z1571,Z1571⟩,⟨(R (R Z2607 u116 116) u122 122),Z6979,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3680,(R Z7756 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3974 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4937 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),Z6246,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2878,Z7227,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R Z4094 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5225 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6538,Z2151,Z2151⟩,⟨(R Z3235 u64 64),Z7522,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4718 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R (R Z5504 u91 91) u120 120),Z1481,Z1481⟩,⟨Z2403,Z6824,Z2403,Z2403⟩,⟨Z3493,(R Z7673 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5856,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2672,(R (R Z7026 u64 64) u104 104),Z2672,Z2672⟩,⟨Z3727,(R Z7787 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R (R Z5029 u109 109) u112 112),Z1108,Z1108⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6378 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u121 Z2940 121),Z7254,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4198 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1310,Z1310⟩,⟨(R Z2186 u122 122),Z6574,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,Z7578,Z3323,Z3323⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4750 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1511 32),(R Z5710 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2420,(R (R Z6880 u46 46) u64 64),Z2420,Z2420⟩,⟨Z3566,Z7694,Z3566,Z3566⟩⟩,⟨⟨Z908,(R (R (R Z4852 u14 14) u78 78) u112 112),Z908,Z908⟩,⟨(R u102 Z1739 102),(R Z6006 u104 104),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u53 Z2732 53),(R Z7091 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3776,(R (R Z7836 u64 64) u104 104),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R (R (R Z7842 u64 64) u104 104) u116 116),(R u1 Z8 1)⟩,⟨Z916,(R (R Z4859 u14 14) u78 78),Z916,Z916⟩,⟨(R u102 Z1750 102),Z6034,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2738 117),Z7108,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4005 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R Z5040 u112 112),Z1116,Z1116⟩,⟨Z1981,Z6402,Z1981,Z1981⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7264 u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4219 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R (R Z5303 u87 87) u120 120),Z1317,Z1317⟩,⟨Z2196,(R Z6598 u64 64),Z2196,Z2196⟩,⟨Z3339,(R Z7596 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4757 u14 14) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1531,Z5724,Z1531,Z1531⟩,⟨Z2446,(R Z6899 u116 116),Z2446,Z2446⟩,⟨Z3577,Z7702,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z6106,Z1803,Z1803⟩,⟨(R u53 Z2755 53),(R Z7139 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4026 u14 14) u78 78),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1137,(R (R Z5098 u91 91) u120 120),Z1137,Z1137⟩,⟨(R Z2025 u104 104),Z6456,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7342 u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z493,(R Z4350 u91 91),Z493,Z493⟩,⟨Z1358,(R Z5378 u120 120),Z1358,Z1358⟩,⟨(R Z2238 u123 123),(R Z6662 u104 104),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3386,Z7640,Z3386,Z3386⟩⟩,⟨⟨Z723,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z723,Z723⟩,⟨(R u32 Z1559 32),(R Z5775 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6930 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7731 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1018 u116 116),(R (R Z4897 u14 14) u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),(R Z7184 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4047 u14 14) u78 78),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5188 u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6498,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3199,Z7501,Z3199,Z3199⟩⟩,⟨⟨Z546,(R Z4650 u112 112),Z546,Z546⟩,⟨Z1464,(R (R Z5460 u91 91) u120 120),Z1464,Z1464⟩,⟨(R Z2290 u112 112),Z6738,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5828 u109 109) u120 120),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2623,Z6989,Z2623,Z2623⟩,⟨Z3689,(R Z7763 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3980 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R (R Z4962 u91 91) u120 120),Z1093,Z1093⟩,⟨(R u117 Z1909 117),Z6266,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2916 57),Z7233,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4116,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R Z5260 u87 87) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2163,Z6549,Z2163,Z2163⟩,⟨Z3257,Z7536,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,(R Z5547 u120 120),Z1496,Z1496⟩,⟨Z2408,Z6830,Z2408,Z2408⟩,⟨Z3527,(R Z7678 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z875,(R (R Z4817 u14 14) u78 78),Z875,Z875⟩,⟨(R u65 Z1692 65),(R Z5871 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2691 u60 60),Z7042,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3737,(R Z7795 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3797,(R (R Z7849 u46 46) u116 116),(R u1 Z14 1)⟩,⟨Z930,(R (R Z4863 u14 14) u78 78),Z930,Z930⟩,⟨Z1770,Z6054,Z1770,Z1770⟩,⟨(R u117 Z2742 117),(R Z7114 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4009 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R Z5053 u120 120),Z1120,Z1120⟩,⟨Z1992,Z6414,Z1992,Z1992⟩,⟨(R u57 Z2954 57),(R Z7287 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4238 u87 87) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,(R Z5317 u91 91),Z1325,Z1325⟩,⟨Z2212,Z6610,Z2212,Z2212⟩,⟨Z3353,Z7602,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z708 16),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5733 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6907,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3586,(R Z7708 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z6126,Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R (R Z7159 u46 46) u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u102 Z264 102),(R (R Z4031 u14 14) u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1153,Z5113,Z1153,Z1153⟩,⟨Z2029,(R Z6470 u104 104),Z2029,Z2029⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7364 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z514,Z4382,Z514,Z514⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2242,Z6677,Z2242,Z2242⟩,⟨Z3415,Z7644,Z3415,Z3415⟩⟩,⟨⟨Z745,(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),Z745,Z745⟩,⟨(R u32 Z1563 32),(R (R Z5789 u109 109) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,Z6964,Z2560,Z2560⟩,⟨Z3637,(R Z7739 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4904 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),Z7203,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4062 u91 91),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1235,(R Z5206 u87 87),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R Z6518 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3206 u122 122),(R Z7510 u116 116),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4679 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1472,Z1472⟩,⟨(R Z2319 u46 46),Z6767,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3471,(R Z7665 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1607 32),(R (R Z5839 u112 112) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2658,(R Z7000 u64 64),Z2658,Z2658⟩,⟨Z3696,(R Z7776 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,Z4977,Z1100,Z1100⟩,⟨(R u102 Z1959 102),(R Z6286 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2921 57),(R Z7237 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,Z4146,Z387,Z387⟩,⟨Z1291,(R (R Z5273 u87 87) u120 120),Z1291,Z1291⟩,⟨Z2169,Z6558,Z2169,Z2169⟩,⟨Z3261,(R (R Z7566 u64 64) u116 116),Z3261,Z3261⟩⟩,⟨⟨Z615,(R (R Z4742 u14 14) u78 78),Z615,Z615⟩,⟨Z1500,(R Z5564 u109 109),Z1500,Z1500⟩,⟨Z2412,Z6839,Z2412,Z2412⟩,⟨Z3534,(R (R Z7683 u46 46) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z888,(R (R Z4821 u14 14) u78 78),Z888,Z888⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z7051 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3753,(R Z7816 u64 64),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z4868 u14 14) u78 78) u109 109),Z941,Z941⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R u117 Z2747 117),Z7118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4016 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R (R Z5069 u87 87) u120 120),Z1124,Z1124⟩,⟨Z2014,Z6430,Z2014,Z2014⟩,⟨(R u57 Z3011 57),(R (R Z7292 u64 64) u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4272,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1336 u122 122),(R Z5333 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2219,(R Z6626 u64 64),Z2219,Z2219⟩,⟨Z3372,(R Z7631 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z712 16),(R (R Z4766 u14 14) u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R Z1551 u78 78),(R Z5739 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u16 Z2463 16),Z6914,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3594,(R (R Z7719 u46 46) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7167 u46 46),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z301,(R (R (R Z4035 u14 14) u78 78) u120 120),Z301,Z301⟩,⟨(R u32 Z1184 32),(R (R Z5168 u109 109) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,(R Z6486 u116 116),Z2040,Z2040⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7384 u46 46) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z523,Z4414,Z523,Z523⟩,⟨(R u32 Z1400 32),(R Z5414 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2266 u60 60),(R Z6690 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3422,(R Z7648 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z749,(R (R Z4785 u14 14) u78 78),Z749,Z749⟩,⟨Z1567,(R Z5801 u112 112),Z1567,Z1567⟩,⟨Z2582,(R Z6976 u104 104),Z2582,Z2582⟩,⟨Z3645,(R Z7748 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3954,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),(R (R Z4930 u87 87) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1883 53),(R Z6226 u116 116),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2846 117),Z7215,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4088,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6533,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3232 u64 64),(R Z7516 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4702,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1476,(R Z5498 u91 91),Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6819,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3488,(R Z7669 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R (R Z5848 u112 112) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2665 u123 123),Z7006,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3722,(R (R Z7783 u46 46) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3988 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,(R Z5021 u109 109),Z1104,Z1104⟩,⟨(R u102 Z1970 102),Z6362,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2928 57),Z7245,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4182,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z5283 u87 87),Z1302,Z1302⟩,⟨Z2180,(R Z6566 u64 64),Z2180,Z2180⟩,⟨Z3317,Z7575,Z3317,Z3317⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4746 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1505,(R Z5582 u120 120),Z1505,Z1505⟩,⟨Z2416,(R (R Z6873 u64 64) u104 104),Z2416,Z2416⟩,⟨Z3540,(R (R Z7687 u64 64) u116 116),Z3540,Z3540⟩⟩,⟨⟨Z899,(R (R Z4849 u14 14) u78 78),Z899,Z899⟩,⟨(R Z1735 u38 38),Z5989,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2728 53),Z7086,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3761,(R Z7831 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1796,(R Z6086 u46 46),Z1796,Z1796⟩,⟨(R u117 Z2751 117),Z7128,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z5081 u112 112),Z1128,Z1128⟩,⟨Z2021,Z6450,Z2021,Z2021⟩,⟨(R u57 Z3015 57),Z7335,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4314 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1340 u122 122),(R Z5366 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2228,(R Z6646 u116 116),Z2228,Z2228⟩,⟨Z3380,Z7635,Z3380,Z3380⟩⟩,⟨⟨Z716,(R (R (R Z4770 u14 14) u78 78) u87 87),Z716,Z716⟩,⟨(R u32 Z1555 32),(R Z5748 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6923,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7727 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4892 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6158,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z7176,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z306,(R (R Z4043 u14 14) u78 78),Z306,Z306⟩,⟨(R u32 Z1200 32),(R Z5179 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2053 u38 38),(R Z6492 u64 64),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3180 u64 64),(R (R Z7393 u46 46) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z541,(R Z4574 u120 120),Z541,Z541⟩,⟨(R u124 Z1436 124),(R Z5425 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2276 124),(R Z6702 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3428,Z7652,Z3428,Z3428⟩⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4791 u14 14) u78 78) u109 109),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1572,(R Z5813 u120 120),Z1572,Z1572⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6981 u64 64),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3682,(R (R Z7757 u104 104) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3975 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z6250,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2880 u64 64),Z7228,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4100,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R Z5229 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z6541,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3237,(R Z7525 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z580 68),Z4730,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1484,(R (R Z5505 u91 91) u120 120),Z1484,Z1484⟩,⟨Z2404,(R Z6825 u46 46),Z2404,Z2404⟩,⟨Z3495,(R (R Z7674 u46 46) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5858 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2673,(R Z7030 u64 64),Z2673,Z2673⟩,⟨Z3729,Z7788,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3993 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,(R (R Z5032 u109 109) u120 120),Z1110,Z1110⟩,⟨(R (R u102 Z1974 102) u104 104),Z6382,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u121 Z2941 121),(R Z7256 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4210 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R (R Z5296 u87 87) u112 112),Z1311,Z1311⟩,⟨(R Z2187 u122 122),(R Z6578 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3331,(R Z7582 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4751 u14 14) u78 78) u87 87),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1513 32),(R Z5713 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2421,(R Z6882 u64 64),Z2421,Z2421⟩,⟨Z3568,(R Z7695 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z911,(R (R Z4853 u14 14) u78 78),Z911,Z911⟩,⟨(R u102 Z1743 102),Z6010,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u53 Z2734 53),(R Z7093 u116 116),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3778,(R (R Z7837 u46 46) u104 104),Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36270 ok36270)
