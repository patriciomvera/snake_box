import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s40043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1153049059767681072) (lf 155653)) (node (lf 3288670247) (lf 1144040757645852677) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 124807321600014) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 8191029990041315360788) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812045835) (lf 3506533) (lf 140753059168360) (lf 1812045835)) (node (lf 105015105872015) (lf 9371972905825460846638) (lf 105015105872015) (lf 105015105872015)) (node (lf 679955) (lf 828759095103651888) (lf 679955) (lf 679955)) (node (lf 2089199) (lf 8191147084731138834454) (lf 2089199) (lf 2089199))) (node (node (lf 100615582834835) (lf 1080959575597105157) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 8486466144289054965814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357961290) (lf 1022438075651555408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549813) (lf 1153049058291286042) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612431) (lf 1144016568389681157) (lf 6375612431) (lf 6375612431)) (node (lf 1126002723126591642) (lf 1035945570093285462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153043564894748832) (lf 5682272792713718054926) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 9445881521099733975230) (lf 7674728330355460833316) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204359) (lf 3350935) (lf 8560172056890246201400) (lf 1204359)) (node (lf 12416589993) (lf 139646433427461) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022424877485293588) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 855780696156143636) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 1153049061915164752) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 819754096281436212) (lf 16174686383) (lf 16174686383)) (node (lf 5973254165) (lf 140754334122032) (lf 5973254165) (lf 5973254165)) (node (lf 141303419347121) (lf 999903580947988502) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825475609) (lf 981883683739484212) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 1035927977907241014) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 1044959923018727518) (lf 761947) (lf 761947)) (node (lf 17114783927) (lf 7231952427191074488352) (lf 17114783927) (lf 17114783927))) (node (node (lf 2885984291) (lf 1135024762902249558) (lf 2885984291) (lf 2885984291)) (node (lf 4094107697) (lf 9298194960918998990938) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132933) (lf 6493974567954688507918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 8117360117232259432486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3490125) (lf 120959030493244) (lf 1351813)) (node (lf 12550758539) (lf 9371756733043346669614) (lf 12550758539) (lf 12550758539)) (node (lf 14027415751) (lf 1022413882771505178) (lf 14027415751) (lf 14027415751)) (node (lf 1859787) (lf 140750240251924) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 9298122882434240004148) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 1044936275599843384) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 6789122479731647971354) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 1144013269854748679) (lf 6107389979) (lf 6107389979)) (node (lf 3825655861) (lf 8486484160886587736122) (lf 3825655861) (lf 3825655861)) (node (lf 17114587355) (lf 7674566187574735667212) (lf 17114587355) (lf 17114587355)) (node (lf 1007675) (lf 999903581619077152) (lf 1007675) (lf 1007675))) (node (node (lf 99517145063587) (lf 119855828107354) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 1080990362460094566) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 7231916388498450808846) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 7231952435987167510576) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3277145) (lf 140753058463804) (lf 1187975)) (node (lf 26941189316623) (lf 9371783754641110941742) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 1022424878290599968) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941733) (lf 6493974572352735019030) (lf 1941733) (lf 1941733))) (node (node (lf 10403111059) (lf 9060679685) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1080962874669400116) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 138003609010270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 8191183115727181119514) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 1135007170716205110) (lf 14832328845) (lf 14832328845)) (node (lf 101717040758936) (lf 9372026955618059157562) (lf 101717040758936) (lf 101717040758936)) (node (lf 14966988961) (lf 1153022669072302092) (lf 14966988961) (lf 14966988961)) (node (lf 1153060609606910172) (lf 1153043561135718432) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88859811120685952419553286) (lf 125352379449351) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1022413881831981068) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 990896381156360206) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 972881984928546864) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 990893079265771576) (lf 286727)) (node (lf 3825541157) (lf 131950321795184) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1022435872199081998) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461608) (lf 6789122476433113088020) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403029131) (lf 3424615) (lf 1153035866970128452) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 1080959576134516782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 138000520937520) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8117396137233185439766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963853893275631750) (lf 95666438078510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 8412697182392592056374) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 1130524467245318232) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523817079) (lf 1153012774809681952) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375530511) (lf 981902375437156438) (lf 6375530511) (lf 6375530511)) (node (lf 68723570860085) (lf 9298239994716249522262) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 675618013457858574) (lf 811075) (lf 811075)) (node (lf 17249067261) (lf 1153029267752779812) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335435) (lf 3473729) (lf 8117504242315940200504) (lf 1335435)) (node (lf 3959808043) (lf 1144052852273938437) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022439171136667668) (lf 14698504331) (lf 14698504331)) (node (lf 1007659) (lf 855785094202720276) (lf 1007659) (lf 1007659))) (node (node (lf 1140973581) (lf 3424627) (lf 1153049062452035672) (lf 1140973581)) (node (lf 16174686353) (lf 8043618184630142189620) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063285182484) (lf 104465953480760) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 141303419117745) (lf 8117450180428713984022) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 5903597691702104670220) (lf 16980353243) (lf 16980353243)) (node (lf 66528440295513) (lf 8191183119025716002848) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 175925887434800) (lf 9372026973210245202010) (lf 175925887434800) (lf 175925887434800)) (node (lf 128108474179749) (lf 7231844330904412749838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 8560118003799113007142) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3342673) (lf 1044942872669356092) (lf 319495)) (node (lf 11879620749) (lf 8412535048407959912494) (lf 11879620749) (lf 11879620749)) (node (lf 16040730823) (lf 1022424877887946778) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023323630321834) (lf 1153040261795479572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 8855419039062914973748) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 12751495228) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 1153009475872096282) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 963870384741597238) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 9371927876426256826426) (lf 8120639543) (lf 8120639543)) (node (lf 14967070935) (lf 7231862344203410636812) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 8191237162221244547104) (lf 2056379) (lf 2056379))) (node (node (lf 12148088997) (lf 1135026961925505114) (lf 12148088997) (lf 12148088997)) (node (lf 598085) (lf 1144040757646000230) (lf 598085) (lf 598085)) (node (lf 135805324288167) (lf 1153018271159943182) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277079) (lf 8560118009296671146032) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3440987) (lf 999906882167226436) (lf 1187973)) (node (lf 11142328842871013457934) (lf 963865985822670894) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 7583965201) (lf 140752723378208) (lf 7583965201) (lf 7583965201)) (node (lf 8523751535) (lf 7231844335302459260950) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 819750798753185838) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1144013269855305780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1022425980218163268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 882809990904578074) (lf 2007157) (lf 2007157))) (node (node (lf 14832279693) (lf 981886982274367546) (lf 14832279693) (lf 14832279693)) (node (lf 33539064487963) (lf 8412697199984778100822) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832836769) (lf 8191237151226128269324) (lf 14832836769) (lf 14832836769)) (node (lf 1720444884832141422) (lf 6789194542823244169252) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 127005875314855) (lf 1144039658134208517) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 1022425976460066828) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 8117459183229922230286) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 8117450194722365145136) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 882809992917844024) (lf 548883)) (node (lf 7046897705) (lf 1135039055815114759) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1044959917650018318) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 6789140490831622602772) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476885643) (lf 3359083) (lf 1153043563551637572) (lf 11476885643)) (node (lf 3288719401) (lf 1144009971320422446) (lf 3288719401) (lf 3288719401)) (node (lf 6241853523) (lf 1130522265537675312) (lf 6241853523) (lf 6241853523)) (node (lf 13577312605488510992464) (lf 990874387568099350) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 819754091852234757) (lf 1253401) (lf 1253401)) (node (lf 11437512781245968695318) (lf 9298140897932261146678) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245066907) (lf 140752723837016) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 7231916398394055458848) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288081172219478030) (lf 1026938371845161046) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 140200551866551) (lf 9372081014206750490710) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 1153003977508569102) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 8191291207615796346916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1153040264211398712) (lf 1597603)) (node (lf 10994520702000933650442) (lf 6715425586424339398702) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241787917) (lf 124804636573718) (lf 6241787917) (lf 6241787917)) (node (lf 1941731) (lf 8117396136133673811988) (lf 1941731) (lf 1941731))) (node (node (lf 2214731789) (lf 3252619) (lf 1153049062854688862) (lf 2214731789)) (node (lf 3959857203) (lf 837768494790950964) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1022431476971077688) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464107209818288) (lf 8117504223624242528278) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393365) (lf 98964099989509) (lf 12416393365) (lf 12416393365)) (node (lf 135801968320663) (lf 8043744288718243676218) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 5903633720499123699724) (lf 1826911) (lf 1826911)) (node (lf 66527500640313) (lf 882793492458733600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 1035947767908483079) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1035953266674679908) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 8191075022739054264334) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260685) (lf 140750240399398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3473749) (lf 1044949469739221052) (lf 1368199)) (node (lf 96768433094796) (lf 9297978763947629002798) (lf 96768433094796) (lf 96768433094796)) (node (lf 13624729743) (lf 792721501991600160) (lf 13624729743) (lf 13624729743)) (node (lf 925805) (lf 5903651740395191353366) (lf 925805) (lf 925805))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 124809468690492) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 7674638252865355120666) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868947) (lf 1026920779524898870) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639513) (lf 9298185936127558189114) (lf 8120639513) (lf 8120639513)) (node (lf 14967087321) (lf 6789194529629104635916) (lf 14967087321) (lf 14967087321)) (node (lf 14020088513050675216444) (lf 8191291205416773091360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 1144034161180262490) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 9372081028500401651824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 8191183109130111352846) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 891809487940714544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3244383) (lf 140751448555600) (lf 1253521)) (node (lf 105015240155303) (lf 8855419035764380090414) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974481) (lf 1022424878559035428) (lf 1974481) (lf 1974481)) (node (lf 8523735087) (lf 8560009908611962896406) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 963865986829303854) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 8412553067204515938358) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901705) (lf 1022439174357893188) (lf 8120901705) (lf 8120901705)) (node (lf 8121131061) (lf 140750240301082) (lf 8121131061) (lf 8121131061))) (node (node (lf 120957017735308) (lf 1080966174076698682) (lf 120957017735308) (lf 120957017735308)) (node (lf 11585104750433446215706) (lf 9298140915524447191126) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17248755921) (lf 8191345237617185357836) (lf 17248755921) (lf 17248755921)) (node (lf 141304358953183) (lf 7231952429390097743908) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005875364007) (lf 1080990361923141637) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1044959917515800588) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 8191345238716696985614) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 8191291214212866113584) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 999903583229689912) (lf 1204357)) (node (lf 15637749927) (lf 138546787581957) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 8117306064141126238228) (lf 893003) (lf 893003))) (node (node (lf 1155211) (lf 3375473) (lf 1153043563685855302) (lf 1155211)) (node (lf 7583703057) (lf 8043600170231632674868) (lf 7583703057) (lf 7583703057)) (node (lf 6241804309) (lf 1130524464560963632) (lf 6241804309) (lf 6241804309)) (node (lf 141303419363505) (lf 882809990636142614) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 1026920778652483638) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1130531064583618652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798647) (lf 8191147090228696973344) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319065) (lf 1080981567373705302) (lf 1319065) (lf 1319065)) (node (lf 1144019321196298414) (lf 9298185953719744233562) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 855768601125404686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 1153042461892509732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3342663) (lf 1153043562746331192) (lf 303109)) (node (lf 1400971) (lf 8412526041208705155118) (lf 1400971) (lf 1400971)) (node (lf 12249124497688330010636) (lf 1022438071759241238) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1958115) (lf 104463537242132) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 8412679166894570913844) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1022438074040942648) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 8191345243114743496726) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 1135006071070359604) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 963872582892437562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 8117243009348296425484) (lf 8523604055) (lf 8523604055)) (node (lf 13872496542763149099064) (lf 140748226265120) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414891845003001860) (lf 1080983766396960858) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9372026978707803340900) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1153012773601722382) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178773) (lf 1153043561538371622) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3424599) (lf 1044956066809086012) (lf 335897)) (node (lf 129753781928076) (lf 8486340039101441851438) (lf 129753781928076) (lf 129753781928076)) (node (lf 16040845455) (lf 124805307662368) (lf 16040845455) (lf 16040845455)) (node (lf 16175177957) (lf 855768601662275606) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 9371972909123995729972) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 124808529952848) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 828746997858500634) (lf 2023603) (lf 2023603))) (node (node (lf 10805797005) (lf 100063611633669) (lf 10805797005) (lf 10805797005)) (node (lf 833265998702641304) (lf 9298194943326812946490) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967054545) (lf 855785093665849356) (lf 14967054545) (lf 14967054545)) (node (lf 141304224653533) (lf 8191345248612301635616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 56628540203047) (lf 1080989263820882020) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1022401787203895308) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 990869989521588238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 999895880608219184) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3375461) (lf 999920076306759772) (lf 1646745)) (node (lf 131404458762415) (lf 8486529190285791756334) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 6789194535126662774806) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 981880385338818606) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 9297996782744185028662) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384921) (lf 1022438074980466758) (lf 14564384921) (lf 14564384921)) (node (lf 958565) (lf 8191345245313766752282) (lf 958565) (lf 958565))) (node (node (lf 2214813711) (lf 102262634921991) (lf 2214813711) (lf 2214813711)) (node (lf 105015911211163) (lf 1026938370838528086) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153043565163249872) (lf 6789068429939049660430) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 140204310388927) (lf 104464610983972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8486322024707362447494) (lf 126452763656294) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 1022407284896333838) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 5903633724897170210836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391797) (lf 1153040263674527792) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 104465953161272) (lf 548869)) (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1022424877082640398) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 1153003977911222292) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3539301) (lf 8560181070686570725444) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 8855473078959908634670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1022418282294476848) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 1153018271696814102) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 1080959577006932014) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098979476296204436) (lf 8855401025763917086774) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357961242) (lf 1044959922079203408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547829) (lf 8117306070738196004896) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127759) (lf 1144016568860000314) (lf 1812127759) (lf 1812127759)) (node (lf 9224227823600260169882) (lf 9298194958719975735382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153042465383121056) (lf 5903633721598635327502) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 9445881521099197104318) (lf 7969876235535350530084) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335431) (lf 3375425) (lf 1153029269094957112) (lf 1335431)) (node (lf 15637815465) (lf 139646903238776) (lf 15637815465) (lf 15637815465)) (node (lf 1794251) (lf 1022425976996937748) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 8117360107336654782484) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 3539313) (lf 8191345279398627213400) (lf 11745239183)) (node (lf 132503030849705) (lf 9297978767246163886132) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241689621) (lf 101161714024504) (lf 6241689621) (lf 6241689621)) (node (lf 132507057660081) (lf 140750240268310) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972959257) (lf 981883683873701940) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 9298194941127789690934) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 140752387334238) (lf 8389369947) (lf 8389369947)) (node (lf 16577781975) (lf 7674674284960909033504) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422855203) (lf 1144031962022789206) (lf 3422855203) (lf 3422855203)) (node (lf 4094107681) (lf 9371981937213971415130) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132901) (lf 6789122473134578204686) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 1153018272770555942) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3211601) (lf 122058542137404) (lf 1613957)) (node (lf 11879669925) (lf 6863008546213539004462) (lf 11879669925) (lf 11879669925)) (node (lf 14966989003) (lf 124804905009178) (lf 14966989003) (lf 14966989003)) (node (lf 1859755) (lf 8191237155624174780436) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 3375485) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 9371909858729212428340) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 140749837197368) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 855771900465643546) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 1144013270459334708) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 8855419042361449857082) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 8117288045344570212364) (lf 1827031) (lf 1827031)) (node (lf 2072827) (lf 140750240350240) (lf 2072827) (lf 2072827))) (node (node (lf 12148056227) (lf 1135026961187028997) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 9298240003512342544486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7674638246268285353998) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 7969822198936891752496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3342681) (lf 891820491110137924) (lf 1253511)) (node (lf 61026184060967) (lf 8043744282121173909550) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065127054) (lf 1022431475360464928) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2072813) (lf 6789122477532624715798) (lf 2072813) (lf 2072813))) (node (node (lf 12013723795) (lf 810743599364210734) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9298239976024551850036) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 17181425763) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 104463939895322) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 1144014369836744758) (lf 10805747853) (lf 10805747853)) (node (lf 101716906541208) (lf 1135009369001230394) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248805025) (lf 140746884087820) (lf 17248805025) (lf 17248805025)) (node (lf 1139548161054703836) (lf 1153049058693939232) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 96218610196643) (lf 125353386246244) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503794375) (lf 828739303894351884) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243913) (lf 999903580411117582) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326247) (lf 990896383438061616) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 999900278654730296) (lf 155659)) (node (lf 7046766629) (lf 131950456012912) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1022438071222370318) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 855771900062990356) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3457383) (lf 1153040265016705092) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9298239972726016966702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 104465416609840) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 8191183113528157863958) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026202252887867526) (lf 1135002772535476270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 8486484158687564480566) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610379350227) (lf 1022439175700070488) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147495) (lf 6789194540624220913696) (lf 8121147495) (lf 8121147495))) (node (node (lf 1288081172622163990) (lf 981902375571374166) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 8389107765) (lf 9372026971011221946454) (lf 8389107765) (lf 8389107765)) (node (lf 811043) (lf 855766402102116366) (lf 811043) (lf 811043)) (node (lf 17249067249) (lf 1153030367264423972) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1153035866164822072) (lf 1597579)) (node (lf 3154468875) (lf 1144052852743716988) (lf 3154468875) (lf 3154468875)) (node (lf 6241787979) (lf 140752723279892) (lf 6241787979) (lf 6241787979)) (node (lf 614443) (lf 7231952420594004721684) (lf 614443) (lf 614443))) (node (node (lf 2214731791) (lf 3473779) (lf 8560289170271767347292) (lf 2214731791)) (node (lf 1080961229026295952) (lf 8412553066105004310580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308438262308438036) (lf 124807321944120) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 9445818464107210014928) (lf 8560172038198548529174) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416393367) (lf 1035926879402246196) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1135007169977974838) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 1152999579327774732) (lf 1810651) (lf 1810651)) (node (lf 66528440295481) (lf 8560118000500578123808) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013838499) (lf 1026940570868416602) (lf 12013838499) (lf 12013838499)) (node (lf 175925887434784) (lf 1135026961187274842) (lf 175925887434784) (lf 175925887434784)) (node (lf 134705543946405) (lf 7674566188674247294990) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178765) (lf 1153022670817132582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3375445) (lf 140750642249788) (lf 581639)) (node (lf 15906250917) (lf 8486322024702932336686) (lf 15906250917) (lf 15906250917)) (node (lf 14027382927) (lf 1022438072027676698) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 8191345242015231868948) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 981883682867068980) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 15235268668) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 6789194537325686030362) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 963870384875814966) (lf 12550627467) (lf 12550627467)) (node (lf 3825639465) (lf 8486529196882861523002) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 7969732107153134878732) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 1153029267484344352) (lf 2072701) (lf 2072701))) (node (node (lf 15369314469) (lf 1144034160575987717) (lf 15369314469) (lf 15369314469)) (node (lf 827461) (lf 9372081023002843512934) (lf 827461) (lf 827461)) (node (lf 128108608413863) (lf 828740400788733966) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359007) (lf 1153022671488221232) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253509) (lf 3473755) (lf 1044942878441013316) (lf 1253509)) (node (lf 11142328842871013425166) (lf 9298122879135705120814) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1513271052884049936) (lf 140754333990944) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7584210991) (lf 7969714098252183502870) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 837765197128482862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 9372080995515052818484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022431477776384068) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 972881983452151834) (lf 8389599349) (lf 8389599349))) (node (node (lf 87971266199692) (lf 981886982408585274) (lf 87971266199692) (lf 87971266199692)) (node (lf 32439015923739) (lf 8486484176279750525014) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248788689) (lf 1153029266142167052) (lf 17248788689) (lf 17248788689)) (node (lf 1720444884832141406) (lf 792723698397610020) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 100617059360931) (lf 1144039658604183652) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 1022431474018287628) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 1153030365788028942) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440943) (lf 8191237171017337569328) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 936853188446388280) (lf 548899)) (node (lf 11342766245) (lf 1135039056553410672) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 140752723230734) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 855774099086278676) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3441003) (lf 1153049061109858372) (lf 13624369291)) (node (lf 3288719377) (lf 9372080992216517935150) (lf 3288719377) (lf 3288719377)) (node (lf 5973368901) (lf 990888681689284656) (lf 5973368901) (lf 5973368901)) (node (lf 13577312605488510992432) (lf 999881586957058070) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 819754097153851444) (lf 1677910037) (lf 1677910037)) (node (lf 11437512781245968597014) (lf 9371927874227233570870) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122610245001371) (lf 1022439175968505948) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800663) (lf 7674638256163890004000) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 1035945568885194757) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 8486529214475047567450) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 5903651735997144842254) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 8117540260117842952228) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8191345261806441168952) (lf 7158066364012550996100)) (node (lf 1433771) (lf 6862999539014284247086) (lf 1433771) (lf 1433771)) (node (lf 6241689613) (lf 1022424877619511318) (lf 6241689613) (lf 6241689613)) (node (lf 2056429) (lf 8191183112428646236180) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 9297996781644673400884) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 972878681226281016) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464106941382832) (lf 1153035863883120662) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877013) (lf 98964972961844) (lf 14563877013) (lf 14563877013)) (node (lf 7010591510958326464662) (lf 8412679170193105797178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 855766401967898636) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164312) (lf 990879885126238240) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894308389) (lf 1035947770123173978) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 9298194966416557129828) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 8560009904213916385294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 1153029267886997542) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3490133) (lf 140751447654460) (lf 1630343)) (node (lf 129754184630436) (lf 7896044228741662457902) (lf 129754184630436) (lf 129754184630436)) (node (lf 14966939791) (lf 1022413883174158368) (lf 14966939791) (lf 14966939791)) (node (lf 8389501029) (lf 6493947550754970746902) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 17181728828) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 7969786158045244817434) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868939) (lf 1026920779659116598) (lf 120409073868939) (lf 120409073868939)) (node (lf 94300641405253634983526424) (lf 9371972912422530613306) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967087313) (lf 792710504258076684) (lf 14967087313) (lf 14967087313)) (node (lf 14020088513050138345532) (lf 1153035864554209312) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 1035953265466703877) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1144052852273938552) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266394278) (lf 8560117990604973473806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 936845484885508144) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3277151) (lf 990910678028746840) (lf 1384593)) (node (lf 97318524477583) (lf 981880384332185646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712273) (lf 1022438072698765348) (lf 1712273) (lf 1712273)) (node (lf 16175194343) (lf 1153009475603660822) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 981880382318559237) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 8486340043499488362550) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 1044959921273897028) (lf 8120901657) (lf 8120901657)) (node (lf 8389566565) (lf 1153035864151556122) (lf 8389566565) (lf 8389566565))) (node (node (lf 120956615032972) (lf 1080966174210916410) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178115550791936065562) (lf 9371927891819419615318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564335777) (lf 1153042460281896972) (lf 14564335777) (lf 14564335777)) (node (lf 141304358953151) (lf 7674674287159932289060) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6715398561535624495238) (lf 1080990363332509798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 140752723214348) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 1153042460416114702) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 1153035865627951152) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 140750240546872) (lf 1335429)) (node (lf 11879653541) (lf 138547391594616) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 1022408384810631188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 8191093040436098662420) (lf 892971) (lf 892971))) (node (node (lf 1187981) (lf 3408241) (lf 8191345275000580702288) (lf 1187981)) (node (lf 11216124826914795094032) (lf 8412535051706494795828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5570600981) (lf 999895880944042032) (lf 5570600981) (lf 5570600981)) (node (lf 132507191877809) (lf 936853186164686870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797333) (lf 837768495797583924) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 9298185933928534933558) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 140752253116508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986667575) (lf 1153018272367902752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 117656670634070) (lf 1319057) (lf 1319057)) (node (lf 139650796044470) (lf 9371972930014716657754) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 8117261024846317568014) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3375437) (lf 1153049060304551992) (lf 565253)) (node (lf 11745452195) (lf 8855247898978539700270) (lf 11745452195) (lf 11745452195)) (node (lf 12249124504285802479628) (lf 1022439171270885398) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2056431) (lf 990873288056471572) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 8486466143189543338036) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 990893081346408504) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 1153042460952985622) (lf 958515) (lf 958515))) (node (node (lf 7969822190145161576596) (lf 1135006071204577332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651826838) (lf 9298122885732774887482) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576329145188302934) (lf 6493974566855176880140) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1024123) (lf 936853186835775520) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927598900822020) (lf 119854821228549) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 1135032458745413732) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 6789194530728616263694) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 1153049059096592422) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3539287) (lf 140752253059132) (lf 598041)) (node (lf 129754184581260) (lf 8855274920576303972398) (lf 129754184581260) (lf 129754184581260)) (node (lf 1071978771065159878) (lf 104464342868000) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980517101) (lf 8117261029244364079126) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 8855473082258443518004) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 138003474792540) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 855785094605373466) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 100064484589622) (lf 14832378011) (lf 14832378011)) (node (lf 101717040857256) (lf 9371981919621785370682) (lf 101717040857256) (lf 101717040857256)) (node (lf 17248805081) (lf 7231952416195958210572) (lf 17248805081) (lf 17248805081)) (node (lf 9445872513900345131228) (lf 8560280130087163756576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88858040197222780681601030) (lf 1080989263955099748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 1022405085738827788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 999877188910546958) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1044931877553012784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3391845) (lf 1044956072580546652) (lf 1646761)) (node (lf 131403519221903) (lf 8855464071760653877294) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 1022438072832983078) (lf 712787) (lf 712787)) (node (lf 17114718439) (lf 792716001816215574) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838675991) (lf 1026916381478387758) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319140) (lf 9371783759039157452854) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311374549144) (lf 1022439174492110918) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852564533) (lf 8560280126788628873242) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375612443) (lf 102263642062906) (lf 6375612443) (lf 6375612443)) (node (lf 1126004372998078634) (lf 9298185951520720978006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 999920078052524192) (lf 855765302590472206) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 140204310257855) (lf 990882084149493796) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8486322024707295297670) (lf 126452897874022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1022408384407977998) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 6789077440436839301140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424565) (lf 8191345257408394657840) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 882806686598266936) (lf 90119)) (node (lf 7046766631) (lf 1144040757645852679) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1022425976594284558) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 6789095454835348815892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812062219) (lf 3359079) (lf 1153030369411907652) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 1035923579860729902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 96763667513392) (lf 14698602707) (lf 14698602707)) (node (lf 1958063) (lf 828744798835245078) (lf 1958063) (lf 1958063))) (node (node (lf 118209782145171) (lf 1080959575597105159) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 963870383869182006) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 140752723771472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138554908639412) (lf 6789149504627947126816) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6375563287) (lf 1144016568389681159) (lf 6375563287) (lf 6375563287)) (node (lf 4094124085) (lf 9371981935014948159574) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 6493929531958414721038) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 8117450188125295378468) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8117459206319666413624) (lf 1597575)) (node (lf 15637881001) (lf 139646433427463) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 1022435872601735188) (lf 1663115) (lf 1663115)) (node (lf 811083) (lf 1153018271562596372) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 3359091) (lf 1153042465382170712) (lf 783705509597364358)) (node (lf 132503030849681) (lf 9371765743541136310324) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308438262711205956) (lf 124806918275128) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 141303419314353) (lf 7674728322658879438870) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 1080963974181027894) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369947) (lf 140754334498910) (lf 8389369947) (lf 8389369947)) (node (lf 16577781943) (lf 7969822190140798730272) (lf 16577781943) (lf 16577781943))) (node (node (lf 2886000675) (lf 1144031961552699399) (lf 2886000675) (lf 2886000675)) (node (lf 4094042145) (lf 1080983765390327898) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644037) (lf 720654009731645454) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 828753594928267302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3244369) (lf 17181425724) (lf 122887)) (node (lf 11879669901) (lf 7896026214343152943150) (lf 11879669901) (lf 11879669901)) (node (lf 14027415695) (lf 124807321698330) (lf 14027415695) (lf 14027415695)) (node (lf 2056363) (lf 1153029266679037972) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 8412697181293080428596) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 140752723574840) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 8117288053041151606810) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 837769595174993974) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655849) (lf 981886981401952314) (lf 3825655849) (lf 3825655849)) (node (lf 17114587351) (lf 8191075021639542636556) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 7674728328156437577760) (lf 2089211) (lf 2089211))) (node (node (lf 15369281699) (lf 1135026961791287386) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 9372026979807314968678) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 8117360104038119899150) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 8117396151526836600880) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3359067) (lf 972885284402954308) (lf 1384583)) (node (lf 25841409253391) (lf 8486466139891008454702) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 1022438072430329888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 720658407778156566) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 810743599498428462) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 9372026952319524274228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 17181728958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 990876586591354906) (lf 1728691) (lf 1728691))) (node (node (lf 14832378005) (lf 963872583764852794) (lf 14832378005) (lf 14832378005)) (node (lf 1531963) (lf 1144016568390189114) (lf 1531963) (lf 1531963)) (node (lf 14832836817) (lf 999903580276899852) (lf 14832836817) (lf 14832836817)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707747) (lf 1135032459349426276) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023060679) (lf 1022418279878557708) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 140750240202766) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 999903582692818992) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 1044936275599523896) (lf 286731)) (node (lf 3825606697) (lf 1135039055815114757) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1130524462279262222) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 8191075026037589147668) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 3539303) (lf 8191345268403510935620) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9372026949020989390894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1022424879364341808) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 8560117995003019984918) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386017198214) (lf 1135002772669693998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 30239992635415) (lf 8855419040162426601526) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147479) (lf 792721499374354464) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288081172622163982) (lf 1026938371710943318) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 1423205656064114740) (lf 1135024762164019286) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876195) (lf 8117243010447808053262) (lf 1876195) (lf 1876195)) (node (lf 17249050865) (lf 7969930278730879074340) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8117540271112959230008) (lf 1335443)) (node (lf 3959775267) (lf 1144052852273938439) (lf 3959775267) (lf 3959775267)) (node (lf 6241787973) (lf 792716004433461270) (lf 6241787973) (lf 6241787973)) (node (lf 109412288176133264657432618) (lf 7674674278363839266836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 3506547) (lf 1153043565162250332) (lf 3288473615)) (node (lf 1466419) (lf 8486340042399976734772) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711091220) (lf 104465953677368) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 9445818464107210014896) (lf 1153029266813255702) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322663) (lf 1144014369366933558) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353243) (lf 6051198665889813790732) (lf 16980353243) (lf 16980353243)) (node (lf 66528440164409) (lf 1153022670414479392) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013854883) (lf 1035947767908483077) (lf 12013854883) (lf 12013854883)) (node (lf 175925887369248) (lf 1144034160576233562) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003074085041039229124) (lf 7969714093854136991758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 140748628918310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3391829) (lf 140750776483900) (lf 1171591)) (node (lf 15906250893) (lf 8855256906177794457646) (lf 15906250893) (lf 15906250893)) (node (lf 14966988943) (lf 1130524463084568602) (lf 14966988943) (lf 14966988943)) (node (lf 7584194661) (lf 1153042460818767892) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 9298140896832749518900) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 124807723647036) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 792718200839471130) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 981884783251111990) (lf 14698111115) (lf 14698111115)) (node (lf 8120639541) (lf 8855464078357723643962) (lf 8120639541) (lf 8120639541)) (node (lf 17114587355) (lf 8117306059743079727116) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050675347548) (lf 1153030366995988512) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 1144034161046044762) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571876035) (lf 1135039055815180400) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 855785093800067086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408159) (lf 104465416290352) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384581) (lf 3490139) (lf 140750643249220) (lf 1384581)) (node (lf 105015240155307) (lf 8412697177994545545262) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712329) (lf 1022418281489170468) (lf 1712329) (lf 1712329)) (node (lf 8523735143) (lf 8117288050842128351254) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 837765197262700590) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7896044233139708969014) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 1022435875822960708) (lf 8120901719) (lf 8120901719)) (node (lf 8121131109) (lf 990896381961666586) (lf 8121131109) (lf 8121131109))) (node (node (lf 990879889287708812) (lf 1026922978548154426) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11585104750433446281258) (lf 8855419057754612645974) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832771233) (lf 8191291194421656813580) (lf 14832771233) (lf 14832771233)) (node (lf 1720444884832075870) (lf 1153018272636338212) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 127005338427555) (lf 1144039658134208519) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 1022438071088152588) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 1153035863346249742) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 972881985465417784) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1144046255673950320) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 140754333843470) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 7231862348601457147924) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3457387) (lf 8191345269503022563398) (lf 1155085)) (node (lf 7583703087) (lf 6863008549512073887796) (lf 7583703087) (lf 7583703087)) (node (lf 5973368853) (lf 1022438073504071728) (lf 5973368853) (lf 5973368853)) (node (lf 13577312605488510795824) (lf 1044917583901851670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 819754091852234759) (lf 2214797335) (lf 2214797335)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 1130525567025397852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800631) (lf 7969786161343779700768) (lf 8523800631) (lf 8523800631))) (node (node (lf 270361) (lf 1035945570965700694) (lf 270361) (lf 270361)) (node (lf 140200551833775) (lf 8855464095949909688410) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 6493947546356924235790) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8191327236412815376420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3260743) (lf 8560280143281303289912) (lf 106501)) (node (lf 1400995) (lf 7896017207143898185774) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802479684) (lf 1022425977131155478) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1941707) (lf 8560117993903508357140) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 9371783757939645825076) (lf 3557187603) (lf 3557187603)) (node (lf 65427317923927) (lf 972878682836893752) (lf 65427317923927) (lf 65427317923927)) (node (lf 9445818463007429755056) (lf 8117540252421261557782) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416458905) (lf 98964099989511) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 8486466146488078221370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 7231799293808627335180) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466164280) (lf 999887084515196960) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132748219717271556) (lf 1080983764853276677) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5033730115) (lf 9371981942711529554020) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1153009475066789902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 8191345251910836518950) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3359063) (lf 140751984590908) (lf 335889)) (node (lf 1062946280492531852) (lf 8043618181331607306286) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14966907023) (lf 828750299010629664) (lf 14966907023) (lf 14966907023)) (node (lf 893029) (lf 6789095455934860443670) (lf 893029) (lf 893029))) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579237) (lf 1026919679140855860) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 17181925436) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 8191147086930162090010) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 1080963975053443126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974313) (lf 8855473085556978401338) (lf 101717107974313) (lf 101717107974313)) (node (lf 17248805085) (lf 7674638245168773726220) (lf 17248805085) (lf 17248805085)) (node (lf 114852565098911132447113276) (lf 8191327234213792120864) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 1035953267547095140) (lf 30239724216359) (lf 30239724216359)) (node (lf 125357748953220) (lf 1022395190134030348) (lf 125357748953220) (lf 125357748953220)) (node (lf 8781695141208057757862) (lf 1153022669206519822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 972874282441343024) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3318163) (lf 999917877283504216) (lf 1646737)) (node (lf 131403519221927) (lf 9298140893534214635566) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 140752723410980) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 8191102048734865047574) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147957909) (lf 981880385204600878) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025301) (lf 8855274924974350483510) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495359512) (lf 140752723673156) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024117) (lf 8117540254620284813338) (lf 1024117) (lf 1024117))) (node (node (lf 120957017686156) (lf 102262634921989) (lf 120957017686156) (lf 120957017686156)) (node (lf 11585104749883086422042) (lf 8486529212276024311894) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248755873) (lf 5534689832924518449166) (lf 17248755873) (lf 17248755873)) (node (lf 141304358887615) (lf 7969822192339821985828) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1022398488803180558) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 1153043559927758862) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 8117540266714912718896) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 7969876246530466807864) (lf 1597573)) (node (lf 12416524453) (lf 138546787581959) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 6789194534027151147028) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 3441009) (lf 1153042464845299792) (lf 1171471)) (node (lf 11879702697) (lf 8486322028001467220020) (lf 11879702697) (lf 11879702697)) (node (lf 6241853509) (lf 1022439173015715888) (lf 6241853509) (lf 6241853509)) (node (lf 141303419347177) (lf 972881983183716374) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410069) (lf 963869285229969460) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 140752723869788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783975) (lf 828750296393383968) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 117656804851798) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 8855473103149164445786) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 8191048001141289992206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 6789194543922755797030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3440973) (lf 107764890763324) (lf 1155205)) (node (lf 12550791339) (lf 810743598491795502) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285399777292) (lf 1044959918186889238) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958091) (lf 140747420958740) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 3539321) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 8855401024664405458996) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 1130524465097834552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 1153043560464629782) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1144013269854748677) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9371909862027747311674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070935) (lf 6789122472035066576908) (lf 14967070935) (lf 14967070935)) (node (lf 1040507) (lf 972881983854805024) (lf 1040507) (lf 1040507))) (node (node (lf 10773348927599102173188) (lf 119855693889626) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13624729795) (lf 1144039658134372452) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 792711603769704462) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 828759092486406192) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3211609) (lf 1044957166320730172) (lf 598057)) (node (lf 1433647) (lf 837765196256067630) (lf 1433647) (lf 1433647)) (node (lf 999913480043151502) (lf 124807321747488) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974509) (lf 8191048005539336503318) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 1035926878395613236) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 122058542178398) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 7969822186842263846938) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 100064618807350) (lf 10403094669) (lf 10403094669)) (node (lf 101717040857240) (lf 1080966173204283450) (lf 101717040857240) (lf 101717040857240)) (node (lf 14967054497) (lf 7969822179145682452492) (lf 14967054497) (lf 14967054497)) (node (lf 1153060609606975724) (lf 1153042461624074272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88859811084653856798556166) (lf 125352379449349) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1022407284762116108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 1044913185855340558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 140749300006960) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7379454317793767374980) (lf 3424613) (lf 140752253861980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 1026916380605972526) (lf 96218744414351) (lf 96218744414351)) (node (lf 745555) (lf 1044959919260631078) (lf 745555) (lf 745555)) (node (lf 1958119) (lf 855780696290361366) (lf 1958119) (lf 1958119))) (node (node (lf 5838921751) (lf 1035923580733145134) (lf 5838921751) (lf 5838921751)) (node (lf 1098979476296319124) (lf 8043744286519220420662) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1044959921408114758) (lf 1794139) (lf 1794139)) (node (lf 958517) (lf 1153042461221421082) (lf 958517) (lf 958517))) (node (node (lf 2214780943) (lf 1135009369605242938) (lf 2214780943) (lf 2214780943)) (node (lf 1126004372998078618) (lf 9371972927815693402198) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153043565163249824) (lf 8191020979543525720078) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 9445881521099734106334) (lf 140748494700580) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1022413881966198798) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 855766402504769556) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473717) (lf 1153042462697816112) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 972878680487854136) (lf 155655)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022431474152505358) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 6493974571253223391252) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722763) (lf 3408231) (lf 8191291225207982391364) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 124806381404208) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 855785094336938006) (lf 1974385) (lf 1974385))) (node (node (lf 819738705199775878) (lf 1080959577141149742) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772796967) (lf 9298122883533751631926) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584816600607743361050) (lf 1022438076188426328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023543) (lf 8117315077937450762272) (lf 2023543) (lf 2023543))) (node (node (lf 6375563279) (lf 1144016568994218042) (lf 6375563279) (lf 6375563279)) (node (lf 8389107771) (lf 1080981566367072342) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 6789077437138304417806) (lf 843875) (lf 843875)) (node (lf 141304359002353) (lf 8191237164420267802660) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3440961) (lf 7969930289725995352120) (lf 1204363)) (node (lf 1400875) (lf 139647037456504) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022438071625023508) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 828743699323617300) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3391859) (lf 1153043564893814872) (lf 1187857)) (node (lf 16174686377) (lf 7896044232040197341236) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711205908) (lf 101163324637240) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 132506789224625) (lf 7969876227838769135638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893333) (lf 1035926877187244037) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 9298239977124063477814) (lf 105015642841239) (lf 105015642841239)) (node (lf 1024093) (lf 140753059471464) (lf 1024093) (lf 1024093)) (node (lf 16577650871) (lf 8117396142730743578656) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422871587) (lf 1144031962157006934) (lf 3422871587) (lf 3422871587)) (node (lf 3825606689) (lf 9298239996915272777818) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644005) (lf 855771899660337166) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3260753) (lf 990899676335603772) (lf 188423)) (node (lf 11476967565) (lf 8043600166933097791534) (lf 11476967565) (lf 11476967565)) (node (lf 14966988999) (lf 138001461231642) (lf 14966988999) (lf 14966988999)) (node (lf 1663147) (lf 1153035863748902932) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 140749837393976) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627475) (lf 837769595309211702) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 9298140900131284402234) (lf 3825655833) (lf 3825655833)) (node (lf 2089183) (lf 6789140486433576091660) (lf 2089183) (lf 2089183)) (node (lf 2056411) (lf 8117450185926272122912) (lf 2056411) (lf 2056411))) (node (node (lf 125906229436579) (lf 1135026961187028999) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 1135033558257041510) (lf 565315) (lf 565315)) (node (lf 135805324288199) (lf 8191147080333092323342) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211543) (lf 8191183127821809025072) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3391835) (lf 990899682912469060) (lf 1646727)) (node (lf 11142328842871013457958) (lf 8855401021365870575662) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1712209) (lf 1130524463487221792) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 855771900197208086) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 819750798618968110) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 1135006070466347060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 17181925566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056518695862450) (lf 140747823611930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832377997) (lf 963872583899070522) (lf 14832377997) (lf 14832377997)) (node (lf 33539064487979) (lf 9372080998813587701818) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248788697) (lf 140750240186380) (lf 17248788697) (lf 17248788697)) (node (lf 14093884496544902529118) (lf 1153012775078117412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100617059377319) (lf 1135032459483644004) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036163) (lf 1022424876948422668) (lf 14430036163) (lf 14430036163)) (node (lf 66527500754985) (lf 1153029266276384782) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 140750240481328) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 140749836877880) (lf 286739)) (node (lf 7046832169) (lf 1135039056419192944) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 1022439170734014478) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 1153009475469443092) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624270987) (lf 3309929) (lf 1153042464039993412) (lf 13624270987)) (node (lf 1450033) (lf 1135002771931463726) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1022431476434206768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 1153022669743390742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 1144009971790233646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512781245968695334) (lf 981884782378696758) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610379350171) (lf 140751984681048) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147447) (lf 855780696961450016) (lf 8121147447) (lf 8121147447))) (node (node (lf 1288081172622131214) (lf 1026938369496236039) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 105015911309487) (lf 1144031961552978006) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 8191029986742780477454) (lf 1892579) (lf 1892579)) (node (lf 141304291885296) (lf 8117504231320823922724) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8560262128882793775160) (lf 1597587)) (node (lf 3959775243) (lf 1144052852877934716) (lf 3959775243) (lf 3959775243)) (node (lf 5436383245) (lf 1022413882503069718) (lf 5436383245) (lf 5436383245)) (node (lf 1958125) (lf 7969822183543728963604) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 3539315) (lf 1153049062720471132) (lf 5435957263)) (node (lf 3691421747) (lf 8855274923874838855732) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022424879901212728) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 1153030366324899862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780629) (lf 1080962875676033076) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 9372080996614564446262) (lf 135802505322647) (lf 135802505322647)) (node (lf 2072797) (lf 6789068428839538032652) (lf 2072797) (lf 2072797)) (node (lf 66528305946681) (lf 104464342548512) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8338730055520019054755) (lf 1035947769988956250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175925618933792) (lf 9372081016405773746266) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229092) (lf 8117288046444081840142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 999903582021730342) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3424597) (lf 999913472794427452) (lf 1237127)) (node (lf 15906152589) (lf 819750797746552878) (lf 15906152589) (lf 15906152589)) (node (lf 14966939847) (lf 140754333941786) (lf 14966939847) (lf 14966939847)) (node (lf 8389533805) (lf 1153049057888632852) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 9371927873127721943092) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 124809065988156) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 855780696558796826) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 981884780365135879) (lf 14698373275) (lf 14698373275)) (node (lf 8120639529) (lf 1026922977675739194) (lf 8120639529) (lf 8120639529)) (node (lf 17114587351) (lf 8191093036038052151308) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 8117504229121800667168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369412773) (lf 1144034160575987719) (lf 15369412773) (lf 15369412773)) (node (lf 109964384813188) (lf 1144046255204139120) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805189808295) (lf 8117396132835138928654) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490079) (lf 882802288551755824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646725) (lf 3539291) (lf 999913479236993104) (lf 1646725)) (node (lf 97318524510351) (lf 8486484154289517969454) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 124805576097828) (lf 16174948553) (lf 16174948553)) (node (lf 7449927727) (lf 8191075027137100775446) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556974613) (lf 963865986695086126) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740181) (lf 8043618185729653817398) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 1022438074846249028) (lf 66526426882073) (lf 66526426882073)) (node (lf 991349) (lf 999903581216423962) (lf 991349) (lf 991349))) (node (node (lf 120957017735316) (lf 1026922978682372154) (lf 120957017735316) (lf 120957017735316)) (node (lf 11585104750433446281242) (lf 981902374564741206) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248788641) (lf 1153035863212032012) (lf 17248788641) (lf 17248788641)) (node (lf 14093884496544902529118) (lf 855785095276462116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875298467) (lf 1144039658738401380) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 1022439170599796748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1153040261392826382) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522863) (lf 1153030368069730352) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 990896383974932536) (lf 1138821)) (node (lf 12416524455) (lf 1144046255808168048) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1022399588717477908) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 7674584206371291693076) (lf 1007725) (lf 1007725))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 1153042464174211142) (lf 1206973497100812292)) (node (lf 7583703081) (lf 7896026217641687826484) (lf 7583703081) (lf 7583703081)) (node (lf 6241804357) (lf 990888683299897392) (lf 6241804357) (lf 6241804357)) (node (lf 141303419363561) (lf 140747555176470) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410071) (lf 819754097288069172) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091763) (lf 8855464076158700388406) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675162) (lf 1044959922884509788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798679) (lf 8117360113933724549152) (lf 7986798679) (lf 7986798679))) (node (node (lf 270353) (lf 1035945571099918422) (lf 270353) (lf 270353)) (node (lf 105015844192430) (lf 1026940569861783642) (lf 105015844192430) (lf 105015844192430)) (node (lf 59930430971941) (lf 6789095451536813932558) (lf 59930430971941) (lf 59930430971941)) (node (lf 3416479) (lf 8191345250811324891172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3293511) (lf 1153042463234687032) (lf 172037)) (node (lf 1532075) (lf 8043591159733843034158) (lf 1532075) (lf 1532075)) (node (lf 12249052440094292082700) (lf 1022435872735952918) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1941675) (lf 1153022669609173012) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 990893079735795768) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 1153040261929697302) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 98965107179572) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925142) (lf 8855401027962940342330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604059) (lf 7674521151578461880332) (lf 8523604059) (lf 8523604059)) (node (lf 13872496543863466033208) (lf 1044923081459990560) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773348921001831055364) (lf 1080983764853276679) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13356277955) (lf 9298240002412830916708) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1153011674090078222) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 1153042462026727462) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3408215) (lf 999920069864292412) (lf 598033)) (node (lf 129754184630412) (lf 8412553062806469427246) (lf 129754184630412) (lf 129754184630412)) (node (lf 16040648847) (lf 1022418281220735008) (lf 16040648847) (lf 16040648847)) (node (lf 1024109) (lf 693636810013884438) (lf 1024109) (lf 1024109))) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579221) (lf 9298185932829023305780) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 124807724646468) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 1153018271965249562) (lf 2023635) (lf 2023635))) (node (node (lf 10805797013) (lf 1080963975187660854) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 1035930176930496570) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967087265) (lf 1153018271025725452) (lf 14967087265) (lf 14967087265)) (node (lf 14020088509751603462204) (lf 1153040262600785952) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 30239724199971) (lf 1035953267681312868) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1022399588180606988) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 104463134588942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 990888681219260464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3514795) (lf 140751985426520) (lf 1384601)) (node (lf 105015240155279) (lf 9371927869829187059758) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 124805710315558) (lf 16174948497) (lf 16174948497)) (node (lf 1974511) (lf 1153012774138593302) (lf 1974511) (lf 1974511))) (node (node (lf 810731505810817156) (lf 981880382318559239) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 837769594302578742) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 1022435875957178438) (lf 14564384969) (lf 14564384969)) (node (lf 8389566517) (lf 1153040262198132762) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813719) (lf 102263507845178) (lf 2214813719) (lf 2214813719)) (node (lf 105015911276699) (lf 8855464093750886432854) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248690337) (lf 5903624714399380570126) (lf 17248690337) (lf 17248690337)) (node (lf 141304358756543) (lf 8117396144929766834212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8486322021408760414342) (lf 126451891093509) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1022399588314824718) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 1153049057485979662) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 8191327243009885143088) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 8117450199120411656248) (lf 1138823)) (node (lf 15637749925) (lf 138547525812344) (lf 15637749925) (lf 15637749925)) (node (lf 745547) (lf 124804502355988) (lf 745547) (lf 745547)) (node (lf 1007727) (lf 792714902304587796) (lf 1007727) (lf 1007727))) (node (node (lf 3154239499) (lf 3457393) (lf 1153043564356943952) (lf 3154239499)) (node (lf 11879702673) (lf 8855256909476329340980) (lf 11879702673) (lf 11879702673)) (node (lf 6241853461) (lf 140752723509296) (lf 6241853461) (lf 6241853461)) (node (lf 132507057856689) (lf 990896381693231126) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893717) (lf 963869285364187188) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 8855473083357955145782) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 140754334482524) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 855785095008026656) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 1135024762768031830) (lf 2617548835) (lf 2617548835)) (node (lf 139650796011694) (lf 1035947769116541018) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076771388835266596) (lf 1153006176531857422) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 792724797909237798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3457357) (lf 118760007204924) (lf 1220741)) (node (lf 12550758563) (lf 9297969756748374245422) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285802430476) (lf 792718203456716826) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958059) (lf 999903580813770772) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 963869284357554228) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 999900278990553144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 1153049058022850582) (lf 974931) (lf 974931))) (node (node (lf 6107127819) (lf 1144013270325116980) (lf 6107127819) (lf 6107127819)) (node (lf 1515577) (lf 8412697184591615311930) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 7231844329804901122060) (lf 1827035) (lf 1827035)) (node (lf 1007707) (lf 990896382364319776) (lf 1007707) (lf 1007707))) (node (node (lf 11342749859) (lf 119854821228551) (lf 11342749859) (lf 11342749859)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 855780695753490446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 855785096081768496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 140752387293244) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 9297996778346138517550) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074081079438) (lf 138001461280800) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980484325) (lf 1153006177068728342) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 126452897726469) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9298194940028278063156) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 124809469476958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 8117396139432208695322) (lf 2056371) (lf 2056371))) (node (node (lf 14832328853) (lf 1135007170581987382) (lf 14832328853) (lf 14832328853)) (node (lf 833265998702641304) (lf 9298239979323086733370) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248805073) (lf 8117396131735627300876) (lf 17248805073) (lf 17248805073)) (node (lf 1153060609606975708) (lf 8560289137286418513952) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88859811120682653817520134) (lf 125353252028516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858438) (lf 1022408384273760268) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 140747018305550) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 936853187909517360) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3457381) (lf 140752388079710) (lf 1006739467)) (node (lf 105015105904783) (lf 9298185929530488422446) (lf 105015105904783) (lf 105015105904783)) (node (lf 680003) (lf 140752723427366) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 8117360108436166410262) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 1035923580867362862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 8412679167994082541622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52233044189211) (lf 1022435876628267088) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549861) (lf 1153043560733065242) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375612439) (lf 1135009369739460666) (lf 6375612439) (lf 6375612439)) (node (lf 1126004372998013082) (lf 8855473100950141190230) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153043565163184288) (lf 1153002877996924942) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 9445881521099734106302) (lf 140750240383012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1022418280012775438) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 7969669061156398088212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522869) (lf 1153043562209460272) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p40043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b848e291cb147a0a548e6877507220ebc55081fb0316063418580fd013a467c55f51cd86ba41e42b78f40a3971d2411e83930d061e148e4c6d906f5471e4698864a38b1d2433286670cd62b7451e871d07261e128c6c35d23862b9c8a7873f15d245f4432879d118646fc309918ca2fb1cfc28285030c4245f235cc73f10ce231435c51c38e7e0d743c4878d15d22b8433491bf11aa47063cb886708fa140a8dfc35d0ed946f61c8835aa3770fb485951b98cea1e0a8dbc3ad233b23144638824a32f46ac32451518cee447a8a7c73b11a223543ce87971186219c35cc5050a06186435c874c98fb195c8c645c181c2043a1aec2370b820d742118aca86bb0d7429a8abe8b830d7455f85c10a6a2b2a2e0c5310e92170437287e7829e1d663a4838086bb14c43a487e7159612141ae863d0b83053c28e435d8fce2b2c8a78ae90e3e14c43a487850efa0e4c1c88a3d154212143a489371266108c1ae851502a6054428f917b232e19248d2864b0eb22b7457385870cde1c6439d91b511861e74442915107ae17023f3d14f15d21c7c29887490e7e1a043c2877d07260e443c58789147a2a845708ae7052a19ac32781fb232e467420e852518fa4634461879d0fce2194442826b013a061c8cf86bf0a0d463637a874c98fb226444d879d0f2e1f9c40088c504d61d340c486b7231907ee5708aa1147a24dc2c6858f0b262b5456e81fb0c0e07642ee8c7ca33b1cfc8cb919d0a4a46d63a686f322be2b528cec8c3118a234c3cb87e7113609ac8ce809d08c146ce37a91a18cae46a28a7d1a10e92453c1c185372363053c56544e78e4e0cf2270c4e70dae13828d7c67123371cf438a8768a29f1b9429c8abf05a20b2416786d90a6224dc499919b0a6e2b2c0a9803307ce453c26551ad8cee19228d0d1a1233546ae21284210065468629c8abf0a621d2449b89330a6e2b2c211815302a212148bd85150a3e14a457386f50cae46848d28add23531cf43a691a78fde468a8d2c3ed0e461764232845b0502030c05251a38e7a1c443368768a3431cf433e867715ba2b8438891650fde1d328cfd197233a118c1eb83ed15ba161c2e0519d88ce11c45708651052a1a528cbc1d303b2465c56e519b8e9214c429b853915960d7455f51998b1e19f48cbc3ed0e4617628cac6570eaf1bd43ab5193872a1dfa8c8c219042616ba8c7c58f0b2607d2448c79d112218b2436c65d2242094c15081f48f331e64436518d8d760c528c5c8c710cd46262149187884e00ca8c2c76721e343c443351838cc6094a8c0c5dd0b7d45fe44488d6a2fb1afc3b3517b8b22164c01951798e7a1db28bbc8cb107f228441f51758d2645ce46288c7113545c68608898a2df45ac8b6c66315cd45ae20f873d22cd45a623e85210a01459e46a879710ce23443ce88c30a4a1d3435c8500a2cb19a48b1c73d0ed1458611e8288a2bf1634330911e8fdf450c468479b8f361fba8aec7110e2a2b740f48aa0911322e4444515b8452099a8acc0c7055545063b7914104cd455e316886b114222528aac2b706d9454e11482b706e9454649b84df229f13a48a6c12d020d452e24285148ecf1cf43b3514982720d8a8a3c229052a099a8a2c8652287234c46147ed91421fb28a0c7ed1142236289fc1f30cfe07da89ec0d901ed44ee02f880d0f4b225c3d25139859a1b9c072833684eb01442e2827503e90c0e02082130352074217cc2f90da20c0a89bc051042a09c40f95135890a145a06ec0df01ba1b9a899c2c306f544c60838727021144be1608336a1671c94859512d824204946d644cb8db21b9426f44c38986132c373512b807e04c403e51298b96103488c45cd8b1e1734324512785fa0be4381821f0c1944960288233046a07d2891d11f0c921d1c0aa5121842a084c129511f8e9208dc324511980a2446288ec051042e01f288dc3970d060e6a88cc1f700620fba88bc053081a01f288acf630d1e3d4a889cf190eee3c6a888c1570601443e0b183008fa723043e9510d842601440d481f6905f22fc417510b8e76203c40b879d0f32230c43685030a0a1ae430c8754a2131b142835107846e09640b08380a20b1d0c32f86ff0eb9440e39e87150edd440620b807ca1ff43ec3aa90fd91861e7440788a506da189c36350fb8c2a186c363836d21f322a445c8812a1c31d1c29f90e0a1ef1a1423250f591a6203a879c73d056e1c541ba90dd0ed143c63cb88d4a16b42d428e50ef8e7a19c4114876d21ba0dc2876c341075543ae16183008b5b16342d650e98e8e0d72415c79b1055439e0a08374a1cb198c3b147538ea6186c1b650e38e8e12142a490e18846145286fc747090a1524211851ca1b31cf486f48118e7a43643ce88c321a620443cb88d521bf1dac3b686b70c261d3a869c36f0d76434a86ec8d521b7231c40850d98e7a203c468836f0d821daa86bc2b106d943561e59046a1a70dc430d874ea1a3104c30750cf8e7a2194433879d0f2e230c46a874d0c261d9a866c23706fd432e1c082c9073d0d7621184850a390d6e1ae807706b5432637586570e9d431e378834d0e6d431639f847d0a461402861c73f02820dc2860c8d311a142fe38a876aa17b1c5485dc86d0ed61e6446d50b98a361b941c050b78a3642d6245848d006542ce2c7867f03e21762304c7210f09181e303807b0c11) (ReplayFast.packedGroup 6 0x22e4464521184e207d23e2c8bf0f8947ee09a91fa914f231c45386c68f7723043dd520f80be025c906c7ad0f41482e23b807ca4131c4438c8b2ea40f0ac415b8aa2a40b0c4446b880591722012901c6fb240322e4454c8a90d8d1fe646387f890bf22c442f47b5917e1ed23d6c8c10f5947fe1ce8334a3fb04dc8fdc0c900f947e61c281cf127547de065807ca3eb026c12b51f387160e1c55551f180be06dc8f5c7d30f4147263d188b1108946fe154807c8fab22c43ea51b593d627bc03e516f818601f28b6c13900f90a261508679051145ae86286f50c321d328aec371111614228aac33d066a03840958108a297081c0da4c7d8846452a468c7470d02108c3c286d70a2922563a385190a2e18f48aa488b903220b443748658e8242fa18ac71b0629216611681b4831b06343cb8ab08f3b47243bf476d917221621c0c381156106360c6916c8ed314dc8bc435d905a20620c6c18d0a621d041ae8ae90ed21e7446188d310ca1534565841f028214123b4c5250a822b2a1aec18d0a62198456a86f30cba2b843a0864b0cd20d743b388d111a6230c1c3874e86bb19745708669031a14c43a0864b0e262afc3b6916b0a7a2b2a0c6c741031a2ba4293879d1186234c468835d0ed22b2c44586c1070e46d2445c65d22ca2b823b4c65d15c219a48bc8533157e222c3b4435d8cba2b840c68ae90a4e1e7446188d311a2219446588a1112a19a43308ad50b0a1d04325847918fa2b2c20f862d0a0e14041b5853306ba222c55f4c7d8e82121463e8abe91171c4456e87070c6218bc1f6888b22ba1762445c65d0cc218d4318862f07da116c2e884170c210d7632e8ae1031a2ba433487410ed2198456a86f30b0a1d0446888d711a622e446188a90f3a1b1c23c835c831b0e1c0c64807900e1ae6450888a831b0634319862f0efa1b5c1ae872115420adc8e28abf0e0e198456a86f30e82192c31a875521fe230c24188d31596203c8df851c86bb18d4319851f0a4a1454565418d831a1974570418d831a2ba435c835d0a6e2b2a35cc18d15d219a439e876d031a2ba41ae8acb0c9645ba1aec6630d720634574835d156218d43198ae70f3a1974570866923d62afc242853d0a5614528f7c8d1101e47b639e87690d820db28f5c8c311a623440c68ae923af1cf463ec7130ed11ae6331852715cd06368b686b9159615340c68ab10d722b2c1c387410c9618cc31791d7154218241ca8a3d045247ac40788d318f947ae3a086350c660dc409e852b0a31475e3a0864b0c6a18cc15b91b508f2121455f871b0dea1d3c87f88c30a3e234c28c880f237f04f41b751b58e8218d431985150a3a147c09e879d06de46c687a88c2a31b0a3c14251558dae1e1235cc18d15621ae43318ae70f3a230c469880f10ca0e1c85d51098e82455285dc7410282430c1b7862b22111e763a0864b0e9a1bcc3308ad4831b151c0c64797a31a0d742a38ae8870346341ae854d15d10d761c088670f2e23548d88a3d047a1cf41ae8749217e2a84164838f06f50e0685d8ae70e7a46341ae8381237e18843ce91b51596140435f876aa36b0e0485d8ae7231a0d742a491c3157d1e76292853f15950e061c0864b0c6a18bc85d8ae70e7a23443ce88c30a4e46d28e6c7110cda1d9a85ec4230c9131f646191cc862b03f418a4381870242ec57391b1147a08f41ae8749126e24cc0a3814f02962b2c8bd90bc870342ec57391b1147a08f41ae8749126e24cc1c086e318fa462485e8aca98fb0d7439e91b1147a08f43a4837f071e2a8485f851f11a21e7446190bb15ce1cf463e50bda3ae431285dd1b1147a08f43a4866321760e04368852f0ec542ee8d88a3d047a1cf41ae8749217a0dec1c78aa10e2a42ec3a491b1147a08f4331814f159624cc49b8147029645ec8eb813d0e7a0d7423e8508a3af10743428648a17b053c56586630e7a0d743a486d105921d8c550851f217a475a8f3c5dd0d2547061108362a363479c8d891e7027a1cf41ae8521238219c439e835d11aa1db28f4c41300f9479e12e876521971d2411b90cb06fd475e23e841f0a0146263a490b7070242e416782d123111e963d2805ea16f1d24323823f048242da8dfc73d237d46368c691d6a3cb120c25f51e38e920e4c3c151e18b9618328eec6690615463628f91dd15ce473c565873f06ba46328efc6690ecd477629791d6a3b7225431651d98cea1df28ebd1cf159606341ae85212159475632e84232359474e33c8284a3a314a43af86cf0a29473e0a788c4a39b1bd43a751c58e3e1df28e1c73b0e261daa8c3c7490dca0b3c16891870a3943963a4852b029e146428b86470dca0e0a0c6c18d1596053c0c68acb118b1d2429584230a3107ee3cb88c4831b07ec574818d027a1cfc1ae8749046e0e0436882c9154242fc8e1852f21c9470e57391678e7e107c32b9166a37b1e74461874ea2fb08f432441fb8f122b9c292878b15c21e24573864f06ba1cfc8be88650f3a1bd40fd519f8e9208f41c986830f0a1b641c1517d883e43128a7c74b0f1d0c2e39f914f061645f20c6c73f06ba063428f852f15ce463637a8657083e45a48a2874c831b14840c6835d231a415c1d19079237a40ca35cc7890a462b9a0c6c52103190c2e43287670f3a1adc0fdc8c30e9906361ae91c315ce1ae43cb889b110e20943e6918d0f16)) (q (ReplayFast.packedGroup 6 0x1dbe2a3853f16522c343b7927391aa49c68c5887aa4df108c2948514a297452c936c681238949ae241852524d3107c28052678d02151c3be5265890a498e2958514a4c31c7c2a791daa4bf088c305525d894a213c4345257890a147437384e901ce45328d9cb0d0846121428a851f0a5246cc593524989c2137c2448106a42b14f42428514a4230f2c2cd51fb8e2e16f439984b91d7d47e6111860ea3df1db425e51db8d021df28e8c1fb231614fc58691a58a4642d222ec63d08b9464e81c8731214d45ae1db83eea2d301cc046515d8f221e528aac4ed0e6545068a0875aa2970e7c83f51418a522c3443dc41f10f5441e33e91a4a1ff012c92b50fb8e824572873c73d2281435e10e835ea1a71d2488350bf8e7643fa3a9c73b0ea50236026808ca17348dc8aa50b58e7645aa436c05110d9234e3a390b48c2f185c87d48c78e76434a460c74723a122fe1c391f88f3b1d143ce48b98e9242e245bc74121cd22c62c392488edf1cf43b748af8e8a464a456c74121ad22ae2c39214914b014490848a1844247ea44fc73d23dd216601c8858912f00e48a548858e7a42fa43dc73f22d10dc63a083708b3716142cd40f1806e03c22dec5870b7906ee01c81ba836f00e40db41b9807206e20dac0390369025e01a809681ff011c07f40a1808a02820eec04903b9077e02481de83b701240ed41bd807206f20f0c04903c10f6e02583da87bb012c1ee43d980960f621efc04b07bd1dae39e876a8b7f161c2df484d918e213243bc8c710f51e9e46987a690ab234c442484791a62152400c8d310011f2e46987ca8fbf225c3ef47d7912e1f5a3d8c8970f6120d644b88469067225c41a47bd91621ef2416c8b11065202641688088fff20b43ff485390ee214a420c87710811f3e43b87ce912722848ed488f9142227a43ec8b9116d1fee45c87fa909f22e44274863917221f2410c82110c5212641088489073208441c487590ea223a40fc875103d1fd643a87f48fc321d43f047d990ea1f623c9c8c10f2508c645f82308f2322fc3c847db917e1f6a363c8af0d8d1f9645686c68f5322ac36347a7914a1b1a316c8930c5908c63f2823080bf1ea402f47a18f4e017a3cfc7a100bd1e563cf805e802b1e5400a47938f26005292dc3cb0caa1be421e809504b206c42cf4819903220b446e8766a303199c2c3918090cf14dc0a0836f0d8a1cf41b8862b0d82188c3b388d5118e219c284436d8e820db21bac74106e90dbe3a0836e86e71d041b9474d8e761d323aac73b0ea9432639d90c88a0b1cfc28245098e7e1422280c73f0a01140e39f85028a0f1cfc283459d8b0a16722cfc5850b3d48ee2c8923aa29b013c8a6521d8b1e4872866c749219931f63a38c7c851308cc14451b98e8a46e28ecc74523b123462a688d0a3c71a0c8f151c58e8a4712898c04f226109d610a8274a27f014489f51918b1a464289ec03f2279460e11b91828b83013c2e051358e8e44d2899c749226544a610c912883e701440f941f580a207d20fbc05103ed0fbe02983ee8f031d143c0477f8e8a1dfa3c1c7450f051df63a2877c8f0b1d143c246098e8a18220fcc05103f114663a385188a2f1d1c28b43838e920e0a28ec7470a3914563a385148a371d1c28d475f8e861d7a0d7c593035d0f0e2c883c28bb3163c2ec4109809e0422085c04f0215043e027810e821b013c08640a5809a029207bc03f01ed041e02781068b5f16342d745b38b1a16ca2ebc58f0bad17562c785d48ba7163c2e945d18b1e17420e8c04103a10f3e02183ce87a7010c1e943d180860f421eac04307a90dee3a4837a86fb1d241be437f8e920dfa2d8c58d0b6116d62c685b48ec71d0c3b147618e861d823aec7430eb91d6e3a1875aa48b1cec92252438e76490a91cc0412471489632e9224a31f01448c747918f22005292cc0b701763c8a92bc3f523910236052808d011e192292ac05f01e21eec3d04fbb83b217847dd5253951e0a545e6525187de16441df86e68483190c120823f0dce493e2438489006549367cf8fbd061239ea925cf39201e0e9c7ee52498cda16fa923c04d00a20a1a922c73f0e822d1a921c73f0e7a2eba920c05309c11dbe33787110edd48fe81c83a71ec13ece7d990929e073d1c2cc8f02a47b08dc0ac8256a477102c20883c2a473019401181d0a46f013c028833c901f1cec4075235a18221e2919c5870cde1c649195231845248c2919c1d90b7d48c633891438e76450a917c6f30ca61d3e39d874ea45b08dc12a522b9efa38f4170900e9ecb19dc2388462911b0abc1a085850cde1c640ec8f65061e176c40485bf105a22323a8c73b0ea1435e11490d6a453074c1478266a44f19dc23886b0a3df120c2998502a2871d3c8a191eea37b14cc3b3480fa37a203a8d3c8cf10560ea2842c73b234e1d3a262c4c50dcd3ece7d985bb2109419615882e6a0c7201c9114fa9807a01047d44e99a0ca418c25c8e98a44b00f402082a104660952911c2af06820c3a910c63f0d6122a645c8479115143e687c86c6a41b483402f521f8cee11c43554fa9846e09627d3c03d00821ab431f82549ecb01040218f651f5216647d3521d8ce6174a90dd0f510454866164833490ff228443f52178e8a1d2413b839ca42b19b42de47a391621e8c02f51c988d6472402f51eb80be47ac0da521390fa) (q (ReplayFast.packedGroup 6 0x1d443f791c2a57b149c9538b250dea4b543a888c91186213c43e90f5257a2c0c23d870d09da129c39b842301da0cfc1a68515153e1b9417e52bd8e8e121489a871f0a2a04f431e86410f0a1b9c156837725794bae1a792eaa5e304a408352ef98fa2c0a976c52b25c94ae623d92b8a5d71eec3cf52e9839e4b9e33085b4a5cb2c9c3b78b0d25ca148c23e86f5164a107c32b874d1186471c283813d02822bd411b875905862a7c1ad834d0716402293ac65724ea21ea972cb27161a148c23e86f50ade107c32b874d1186471c43d8507027a05ec0a08af5164a08dc3ac82c3153e0d6c1a6838b1e394b8e0a79188a5ab14fc96a52e190fa204a96fc47b09494b7611b837aa5b70b0c37352d98eb208f41cf52d7909e21f490084a705ae1cda96acb0d0a422c342a38b290a622c94384841f0a862c0c24192c50a014b4e04a843ca51f23540fd874ca517194c379874ca3df08dc899476f8ede4a2c9638b2923de1b24367928f0a6e14e45868b030cfa108c63e83ed09be159422d528fa3de1b3c94592d3161a4b5459386ff0a522c5c28a83cb084e4a3a96ac5270a5642b2966cb2925a22c928f7c76f25164b1c59492cd25164b4c58691ef164e14a43ad86350cbe145458b848b07964a3e1e99090a4af070c12951ef964a1bac9698b0d0ede4a2c9638b290e12349433e9257160613b423d90a72522108c9478565119247bc22d52d3964a4a2c3b792c716524b4638492cfa58a21ea867c47d219d4b3629b8539161a2c0c3a39256a5970fb422d52578e46108c2c7848507da495c26f52c987760f3a963c71d0cf61df2945c5312516151c29f854316522c345818b25258e2c9c37f8fb9162d4b1e2418713219d4a2e2988547165214fc58685431606120c38990cf25162c9a962c79911b61daa95fc6fd2401433e37a8523216b42d4867850111aa4afa961c8b321821daa8f7c3d723dd4b064168844a57f18843b352bd86de2bd2936c5db07ae17428c8c5d10bae18bc33f919124da07ca95dc5db255f13ac399527f8fde1d3a93ec853119949b60d485aea4c70ac41c491d18e9e45068d8836ea1d320fc4284fb98dda120c276925c963f05dc7514a4d843207ca3b7c76f23a229342118b1f1f722c0c29c8b2923b61b5c9314fb980f2121487483e109ee137c27080e122612c7e52684230ede11b48e8807b163e49b45818b2509da429c20584192132116c85886850b7607e47dc4a4da3a22c345268b0d23a22c7c9368b03164a49f493d8b2724fe4504594879911b64732936d1d1163e49b459492af24f94a368c58500949b14d429b8a4ca4ff120c3b7846d23a2476c364927f0a5e15e293fc4eb083249fa8e8c76f00f22c7c29891d1164e150c581810d0a8e2ca433691cd11b2235c46a86b910fa462c94652b989da12f295bc65f0dfe1d6a8e8c53123a22c7a959c85511653d367ab8f4d097239ca94ac33f05f549e63cc87e4a4bb0f2c92e50a9811602923b7d0a924f21dbc59485390a6e4a54581476fa4f22c7c592870b21521dbc19f92b3160614d458691db08461b5c937851509da1bbc5938737251e4ad60fd88b4a56742a493652b1843a0d8293ccb1f21521dbc93e927924da2ca4957d1cd11aa462c8a092af164d49e65819279026a04ac09c8f611d7a429c2c0817d097237d42259098a55f23540fd9167161a31f437a928ea34b07ec8c591a4a55b0384955c12b020d4aa637685df0e694a9e1c58387153e2bd4952c14f25470b0c950c2370eb14a7e43e8868a53b1e843f081daa53704e427d523f8eda21a28c9c23d06f5206640c88668edf2c7c2c390a90ede464c58187170a6a14e45868b290846476c59286c90db21b5c276847b0dde49bc28a8b270a3e1cec94788c9109e21f490084a7094a1cdc16b80ed07962a7c58b81cf05fd464e58f926d164a2ca429b8b0d090a31f4937851f164e1bbc8d0476fa1521dbc0388077164a183c8589193026e04b47b08ebd02ee05f477f8df520fe022c0528277247e3ffa94cc52918f94a5e2ef92118caa484293fc6ef24fe4976290925d10f547ee0e782faa1531dbc03b8b1f0a62151c2a18b29160619b48e688d911ae235435c887d23162c943079297164e450458b91fb0bbe04b427690a8a52f14c48e8c547165247348e888d4a52745143aa50b5a31607ec85a527f878a0f2c58b865f0b59227e07f87c50f291dbe3b7889f24fe2ca49498b030a7249e2949c76f113e49fc59492930a6e4a56586852b18f94a4e592927f16522c7c8e688d5231607ec93e9141164e1bac94792918a4e42b2947c51f236549fe34192870efa2c0c36b927f24f1227e29f85310ede2c7c5868547165219b48e688d911ae235435c887d2316150c0868b03113e2c9c946d1fb22831bfc32f9140a3f72c9458f8b170c0e1bb42ef91fa913f2c7c8e688d52316235c3888587113d4a2e297875ea513120c20f8508913f120c39d85230dea4804156889f027a050457a82330eb14a1e34191c4a50b1a0c3c1528384661922940c59b094a214c44051b38cae1d323b7cb1f0ede14c49408b290a7214dc8d98b02a50314c48ed926d0dae2c0c93fc535161a452e2119262949b2ca49368b028edf293458f876f229649e293ecb25163e2c5c30385df216149ee3759276a4f32c0c59284fb09da429a93bc6570a4a49ac93ad1450e99) (ReplayFast.packedGroup 6 0x95aa2bc5e90e654d163a49344a8ab14f489a5453a81e16723f8c20f0166025c14d87ad0fe15146a078732a89f0b1c06e8300a89b11f463e544ba2c6188c1b654498ff621f490082e9288f125439b54458e6a510e43e889ca0cb0d34832544185920dea1b5c62706d6229aa1fc5fd0ce61aaa8e2c675238950f639884a4a877224c3d45439a702458a9d8c547258d31f69d882af18f950de96483cf076e137aa1ac87f10d550cea17843ca863166c21a942f90822202a16c5410ef950ae20983d4a8530abc3d34f839f0a127c7c1542788260f42a12c14126cd486e90d83a8a8471d14390942185821b9aa0fc5db051e1a4aa0ec1a903e54a5646c88d710fe21f42ce873503624a52a0dc6d905f55026a0488d8a83314f426f5417839e1984129541590ee226a9d4d3a911ad504e2f4859d281e1cd2a08c5e90b35503e43b88b4a81b0b1c07982fca817096c12b81c3047200caa04c88f0d250c2e09e830aa80f1bdc1c4874ea80b16ec8575403827a0dd297fc66125fd500617081b4a7ff039407186e6a7fb08ec0f6867f05094fee0168029017e04a405281eb020d4fe616282cb06b14fde167823f0eb14fd633085aea7e704ac10b832106bd1f8e2dd81dd07be20e43f153f1806a02d43ca45a1882600c41e885a90b4208d412945c78b8e133c1f753ef8cb218329f6c5670aca1ac2231c7030b69117622e84628feb19ec3c245e38f421fd414d41b7809200e40cf85e303ba1f6c3e887950bd606da9ead3d50fa14e1603d9384a6cb01dc9b253eb8e42476a2f1c0390bc617748f851758c9e45d29f4c07b05554f9e876919d27cb193c37b838b0e9d4f8e18280fd26ee3ada9f0c7250cfe07c42e94829911e20a29efc6350c8e094a9eec66327b71c043b1433b841200e402381170f490cce19d86d906654f66112933ea7af047c06884b901fd4f563ed81dca7a7039c37353d1843e00b406e82f7279f169c0e853cd81e2002c04b47c18f8206d29e5c32506321b9a9e4c3290dcd4f1e3ea87af012d4f162d483d0a7871f6c3e847c18fb21f029e0c309033e077a3dbc7ad0f6d028603f80a0a77f16941e851eda18243d48f653bd8dc61b5419c53bb8d7a1b0c9dcd163276f43741b653b5843607428bad1750e994ece8d59378a7630abc1a082e6a3d3010c8f440118f4a017c3e4883901fe00441ec53af880202e48e453ad8b520f529d5c0a307394ea643e8734a74f184c8b153a58f4e22ca9d1c2b7217d4e86360836ca73f0c7c18d921ca73b02b40558f12a73702e40578da0a73304c41805397818209dc90b808ca72b0c74086539380e601c41b15391863a4e3e0958360a71b1bbc37e8ae8a717493c27148ab8e22468c8bf88aaa71308a41345387810e02929c2c07906c145ae203916aa7071c448d192a9270321f446b537f833e06d2934c52b24d14df6368875887070b241c1537782520432984c67d03de1762934d269261214bc5d35309a4d24c245d4851f0dea195c98b871326ed4dee07887bb0f8d4de633e8648a6ef150c5b653758306369a984c52f0a8249a42a28b6d0aaa4c4c3b7871b174e195c23d86f50a3e1d34464876d26122e929b9c2c925b94dc611e9132a6df11ec984536d8caa4c829b5c09726d31ec43df536785620e141b7536580e20aaa934c52f24d10e0e1c7823d07054d8e20f843ca6c30a3c1d7535f8e121daa987c13d0eb14b1607e871b26991e761c9879ca4eb0ab43ac5269a4ea4b149348b5f0282151c99c8bd0a58b49d498792750a8e2f44962876f0f32236c9ae933515154d76164838f23254d6e389876aa6b307c419e52c5a4ea4c3c38a92c4a6af074c1355355a6961e6443d535381c204229a8c2c907224b729a7c13d25414d361a082af06214d2e46d88cd22f21dac30986b70e994d260a08387118d4d1e11490c2a68b0b2437353438e124c5a99cc86f0f320d7446d9338a1cf19c487353418cfa1c8c1f685d0a67f1064308533d855e480299dc62b06e949a623e9268a61f4c3c2a18b88a67345e43b586230d820dd299bc38911594cd63389178a6671c043ae48af8e421a0c45753318e164802997c229116d4cb630d8372a65708cc12b53298e061b9a993c14106e54c4e1c882c90e424c4c3bf53258bbe1672991c68307261e1293ac51f0dea49d2990c3cb0b3d4c7e0e78300a63b0b0c96c92f8a1db0e2c876531b86921cda98cc657262d47ee38191faa62f1d343f7c7ef0ed509061208758a59719f496553158c4a1402989c63f06f54c4638c870f17814c3e24192698a3e49a2986c7230bb14c2e38a870f179d4c2607e930789da12fa97ac2b725e94c1627684a4a6071c6c3878b86a603049c08352ff839e16ba97ec71903b248cc403c807061d4bee2c3871924014be6161837ca5ef1e9c46152f5855e2aba8f2c0fd23c94bce3238256a5ab03f438d91e4a59b0adc1b75299825a043263ec7ff0d8d07e610b81f88f3b1a0c11e879c8edf1dbc96a8c7d259a1e2459485370a722c3494c8b02a59b31f496a876f0f122c949668b0d0a52198c3b186cf0e02145c54f835b029e0d341cd9018a59b1dbc63e878925994bbe3158508a5db04d41b052e585860bf295ec71f0f0931f696a8c7d0d9e452c97252a78846145263ecb2725aa4b9497692bd165231f429c92ee98fb149c96a92bd165231f458186f5254e)))) (q (q (ReplayFast.packedGroup 6 0x10642098fd52a7312847e7553781b2038c0fe86c905fa04ac1928360aa6b039401693ff2a024f3aa99c1f71f3d54c60179528aa5f030ca96cdbd2a5705f40bc8e7b01c23b32a94c4a12a4f0f3c7e7532985824ca2a92c02f0762042425783d8aa470edc20383ceaa430564766551f82ca3f5c0b1951d8862354a2a7c71f0a9e53baa8dc3f507b15466112807caa2f058c6a9551585023f32a89d3ff02115446193832f0dcd543e06c8108aa1b0c7c18b86e68f071a043c1550b8aea3f72a84c22506c5541e10181ff1f7a0bc47b555058032008403e5503802e007c03e550185e60bb437353cd8f5a4f32a7fc3b907a153f617681d0a9f7089430642ef81ee0bbc17a86e6a9f319f42e954f7899a53ca9e2c413278953d61d985bb07b5523e32e948ea9e704b49a954f1807a031403e54ef8d021e12a76c685270d22b61c288ac908f1c3423d86ef0e6e22cc42384c0a36f4f941c591b6a9d71bac3a754e987760f4aa73c5470a7e115e2908bae88a3196490f427b88a2115c324426f84de09ec32454e581a60b8407854e38b4e0c0aa70c12d099a0422a6fc04907f216ec3d087e103bd5376018802d07a201e407b54db80620742a6cc4d501ca0422a6bc0e1229953560fa80290149534e0ff819f03715346112821d0b5d000e41987a500060f62880c0cd2201332e38086ff03a132ae6558ccaa99f12e461e4ca590ee221a641cc83190e0e9c6524c8387460e946414cab874632aa636c08b22f5307e32194ce983b307c6368ca505c63072603c0ab180d533e12c93b504ad533633186cd299714bc3b154c9882a116aa63c21d2721531616f811d01e1530e2c6858f15a22b542f08ad2a96303ac8bd4d03a96233cc1fd8d02a98303c400781b4a97f0b8c9bf54bd8d4a181a890c643296e1b84371858d0b1e164c3668051224207dc181917b05fa0c8407554bb864207daa5cc0bd270d52de020803d04b152d60408096a76b16342c993b4a93b527456e4c1fa96a307c16e8c18a96b0b7c1708c6ea7330d6c9cc8360a96700ec01c8c70a963100c1ff8ceaa95f067c8f554ada702468aa55c0b101722faaa54c7a30f3e1ebc9e6c7bb2799529e01b803b1841529606082770555528e31c864108b552861788cb0a9131a3ca44548b8816522aa4fc07900f60d8aa4ec5dd15c1526e56985df15b532c62c6859319f51fde87a87f697cb32c4657842f17c9526636a86e109ca111c271549788321832a4ac62b0a0d524e2c68593043e0742940c65507964a02a48ccf509423442a47c2a90d61523643a87a0a917163c2c884c907dd522613085e2a0c71c6491981d920c5521e20783d0a90b0a9c11286aca65b00fc996548391aa436c1b753f386060a12685c7db0f2933ee10e81d0987733ec68584b918754f2615086aca65b036c044917aa5ff232c461888f21ea4cb434851e18dfe1d8a894c14d029200ca4f0c6690e12458a49ac70325fd16ae20691e0835b011c0d68d908b4b19842d641ad809236e40258deb035a16ac1908dd50b4a1c0c60a8def13c210342038df7126a379a4f0c703009236e40258deb22d6379c8f08df7126b27846db84a105ee35fa2d2c04b1bd6169460a8dee8b4b44f46bf804b1bd612846f38407227a35fc0d6804b1bd60edc2d2916a8b5706b40258deb126a13446f79129279235fc9f98de7076e45ac38185a58b4a16ac6fb53f3a79235fc0258deb126a13442508deea79344a40258deb126a13446f781ad009236e489e82f705ea1c0c6db8dd522d6379c4f08df723c308648f049e18e6216644f0516b876e0f42894c04b1bd624d42688def09b210242038de7094212746bf8df302ca160249ac04b1bd645ac6f7893500f2101c0858de701b212846bf4935a2d637bc0258deb009236e48948df7021e06b401780d91afe16ac38183d10942379a2d5c1ad009236e49f98dd50e6224d425082e11bce36dc2d583d0a2d7012c6f5812d131d06b60258deb035a30560968c1389a2263e20584fa89bb173c0fb4329884611820d6c1ad1b6a04a40248db9009637ac60a8c13065213742e793ff020d13760248db9009637ac60a8c1325e200bc01680e303ee135c03d83ee865306b46da8129009236e40258deb182a304c195833106520c8489c84d7021106b60248db9009637ac60a8c13035a135c4c784dd0656379226ec04b1bd6304c0d68c15009236e42e793ff021e135e26b84dd0dcd06b60248db922d60ca40d693c9271e37529e4c3a71b9244dc6f2516b842a085c6e483a71ba944663dd80f0931f37bc0248db9009637ac60a8c1322d6379c88c910d225236dc2d98df70b32263c27689e0a23344641958331064244e4084511980f201dc1f79119077e0cc49e45481842e07da89ec127227951fe10a82230bad08fe167823f06f529362ec8a4d0ba151f62da821f0b5950463769410a8f702fc85451878dca461aa3cc4830a1151de1c88608a8eb0f2ca1854738ca6177c94a547191661cda35ad27f0ecd1ace35a862f0d6551be0948108a8db1d34a35d2b50e6551a62de873307ae13ac26f546787da4d04a2d84e90bb2453410c802d03e506de10581b69db33b640bd900aa8cb0f5c233845aa8c704ac086546190aa230aa2fc8cb111e1a428c3c51d0852461aa2ec48509bd516e1f6872309bd46f638991bca31314448c454598cc2) (q (ReplayFast.packedGroup 6 0xb4ca4f8fbca24f00bc25c8fd1080e54a21eec3dd1fa2101c06f8fd52a62387a1eece7b008e096c7ed80df1faa10142698e1f00b200bc1ee93d70f8a127c7eb81671aa64fc4892cfd3081e54a21eed38f07ba354a41cc83900bd0f76016825b1fb60c141ee80df1faa10142698e1f019e4494926912706b20b4c07893d10f714496182825b07ae00b489f81f70ba21b6436b9124a71f00b412d8fdb060a0f7473d80df1faa134c70f938f03e64fb40549536a7db011c202803700b21e549e8c82f07bd4e3e1828e7b008e096c7ed80df1faa10142698e1f006e0164067924d224e54fc1ac8fd305a602d492a43dd8b6e16eca9940df87ba3c349c78fd10816037c73d812d2a0a4f44a9640df81be3f429e8c0bd1e1a11547ec817f1cf603840b5538f87ba3c349c78fd3082a4f4473d812d2a5e54129e8c3dd1e1a4e3c7e9805d82fe54ac02e8fd8a71f134c12d8fdb1c3e00dc02c83dd1e1a02e41fc804b019e1e943df80f105a64e3c73d87950fb605dc0bf952b1d9a3f646de8fcd028e4f441cd839d060a09741408f9f0b7607829e8c7772292492a9c7c3dd1e1a0384766816f02f615447ec43dd85ea3f4c01783dd1f9e44e620883ce87bb0f742178d5289a7387c088811b0226047c08e8f0d1cf63f547de91391aa6134c7e7842f1fa60bd620a82f489a700bc6438c890822134c9ff83d109f61c0c082835ea273387c08f8fd502363c34088802129e2104420a8fcf1fa60f7621683dca24f04a409a924ca24b05640755119805e0f3a12dce1f005e096c7ea84a11f9e172620983ce84b7387c017841904b6169e7eb84a32a4d168e9ff84d389a613ea12dc41904b639ec070812d1d9a13ec2b484cd1e1a05ec7ec425b8ad23c342a8817f1fb10946128863704b50f760b38fd6865b091c32442f5826e032ca8240df82fe3f6422a952c81bb02d47e9405d889a36f202cc0dd1f7a08447ed80df0832104c7ea8fcf00b2128470f4059a71e39ec06e8fbd04223f6c06f840d1fa210647ea84b908263f3c1d982091ed6080c7cf805d00b207f4067802d190e32249e885c903ee0c1407f87c910660f6206fc0dd1f7a08447ed82091ed6080c7cf81fd005a321c64480df27a217240fb832d1f99037e06e8fbd04223f6c1048f6b04063e7c9c78e7b03fa00b40178c871912387c9e28fcf07ba07449e785a305ea07dc0fa82cd2a7a446437380df0c1e1c9c2d3511981ba3ef41018f9f271e39ec6438c890dae03a489c8ecd0502137217ac02f01ba3ef41048f6b04223f6c9e28fcf1c3e54f406e8fbd04123dac1088fdb04063e7c01681fd07ba17249e7938f1cf6321c64482f509f604dc786954f271e39ec073954885eb03747de82111fb608247b5802d03fa07442d193cf04063e7c9c78e7b004e008400c8c871912493c17a86e704ae039c76681771e1a171609b94f087bb00bc06e8fbd04123dac1088fdb278a3f3c70f82031f3e4e3c73d805d00b207f406782d3058e0bf489387030b6e172c2e286111fa219741d984a11faa169c257911907b9169e27d813727da3c347eb817f1fb210b42ac8fd285eb00b489282330b9207cc16686e681bf17140fa86790c1d03762d381fd005e552c16380dd01be387ca838301278a0bd2a83c0df1c3e0374aa585a703fa00bc381942705eb3f3c25095471fa9037e06e954b058e169c0fe802d190e322406f82f52a0e1b9c7cf85cf8b9207da06ec02d0b4e03742e781fd1fb608147cf81f70e3a552c163938f0dae082c7b582f101d6051c1cd8fccaa97169c1ad45cf83fa3f6c1028f9f03ee44fc2e844dd830636f206ec5a7271e39ec0fe802d190e3224aa58fd52a9a037470f92ed06b63c34163830109ba3f6c1028f9f03ee173caa7c6e701d255260bb8ecc89bb00bcaa440dd8b4e07f40168c87191204c406e835f2a0e13747cf554d8b4e0d6c36786c9190e3224a8087031ed607fc1058f9f0b563f6aaa5c5a703fa551e09c8360aa8704e4a8445a78b4e3dac0ff95428b4f00bc2d383230e4e3e7c1028fdb2a823f54aa382f11c3e552625093c51f9d551e0fe802d03a216a47e784a11c3e04c4a845545881a0fba2d3c5a71fb60814aa1cf9f06363f32a9dc5a503a1169ea9d85a6aa8304e4a9a553b990e32249e88e1f005e54041ab8489278a3f3c2508fd52a6b106427d54bb83063f6422a8dbc8b4f321c64482cd271e39ec0fe802d03a2169c37380e91d9a52ec09a94e382ee3c32a5dc1fd06c54e3e0fe8c8719124e3ca5d8fbd06420c947cf820503fe3f6ca9a8f6aa9774e3ca5d8c871912080c10482111f3e3dac7ed833129c54e3e0fe953b1f7a04ac9c7553f8042006420791f6aa77036470f953b00f204b4a988fd4aa7708447ed802f04123dac9e28fcf01b2387ca9d953d89423f52a9dc02f04123dac1088fdb278a3f3c20c953b09f5538ea7193feaa7707f4257953b1f7a4e3e9c7835eaa77036470f805d00b207f4067802d190e3224101820904223e7c7b58fdb03ee172c2e485b71fa24ffc1d994e307ba0b4c88cd119106152ee9c78fbd04063e7c1958fcca71f4e3c7ed94bb03fa321c644953b06421c947cf953503fe3daaa9dc12b03fa0d82a9bd5151b794e3e0fe820504223e7c7de8321271d52ee0fe802d2a6e3f6c10282111f3e52ec7de553781b2387c0fe8c87191254dc9ff87030c1a) (ReplayFast.packedGroup 6 0x53d61ff94f4a653163499454bf83fe52faa42c65d290950061049400a4d314c493452a98e164aa2a87c41109f5074610f81d0a79f087c9e754fd843a53f2a76c1272a1d4dfe0ff937ea8231934a084c1f8c62307aa1fc659287d4c263929308814302a4050539d815e4e729cdc0bb27354e560959394a4df14fc93748b18e2222c2452c2151149454e3a09152a83b02f4a76516b842650720d6c0450359101e203916a8feb1c743fa52e98e064ba2a27d4230e420eeca278032aa4f1c745265521870a0a54a8a551f901220ac18883af1ba305f40bf8dd0aa3b0e2c14a91a727c951061c89440a51f4a3c8cd48d3858e234aa8dc8170f32141aa8bc3490e6941963789064aa2b486c456532b85424caa3c3c7870ec1542e87a836caa0f548c2e854e391160dcaa5dc6130c364ee29f6c7250bb145b6110916ca7af105c35382230c214f4e4538803061d4f4618d9136a77f100405d87948fef105427d43d9870a1fda008c4b307b1000602584b90022000c00087c901fd046602381190f454eb633b82aaa71f014401981ef020d4b7e33b86af25b718d4230524d8d0a117a8fbc41327594786110936506c107462d481d0a27f04943d151278cba1aba892c0c12151446631f864708c9440601283ce9fa718bc31f82529fa3088c88040918126024432448d3858a00ca3fbc2b1115a1fdc174415191a605440194fbd8cae107c29284349f3f04a48fb4f6b8e924b6a6a9d2a1223e052c0a3917a991307bc2e94c8784de304e060808c90c3149c96f428b852a1a4a141c28b0c7e0a0a41cc66b04d1130625e8185098120ce2c3866711211f8e5968a9121662f223efcafb14c242cc5ad47c18cbe47823c9d2dd0cc61b443b145f791aa171e86d92cc8b4f07140d745a38592464a2a5c4850a96145226ec64f280d0bd611490f281bf18bc3c240dda2625364373405d89b2042202dc12b063a041a02cc7a510c213d202bc3cf2a460ee422d401381ba01ec03b8013095e015c17a401380263f5402bc0571cf6036406f8e1e8027004c7e88057182a39ea009c0571cf6037403b807b005e321c644801307ee0fcc1fc8fd51f9e3f6c9df85a28027015c73d80d91c3e037402e8f9f042e3ef41098f6b05c2016c0708ecd00f6016401794e50f721efc41787d707b2004c1d985a70371017626e8fbd00b6015c73d80d91c3e038476680dd00ba087c7b594e501ba017410f8f6b00ae39ec06c8e1f09ba3ef4170807b005e1ee43df882f0fae0f64a6983b30b4f16541e88fce80bb13747de805d1b7a03740398027014a097402d80571cf6036470f8059019e3f6c2dd83df106220dc3dd87e110ea078407883430bee037403d802f079e0f2c7e744dd80ba36f401380dd00e6029412e8059043a08947b58fdb033e1f8a1eec17b1d99017602b8e7b0096016c06c8e1f006e016402e801307b220bc3ca80ab015e3c347e980df0ae63f5202ec0571cf6036470f80dd00ba0f7c2dd8fdb043e08947b58fbd05c2016c02b8e7b01b2387c02c80cf010b1f04078405d80ae39ec0708ecd010a012c06c8e1f006e037403d80cf005e20c43c983b32a4d016e02b8e7b01b2387c0708ecd01ba01dc039807b00b2009c02d811f023a3f547de8217182608741128f9f1fa23dac7ed819f09f612bc2668fd900ba061c6de405d814a09743f1405780ae037403d84af00ee017417ac4fb1fa9096e07493d280bb015c25c84b71fa23f6422a84471b7a3f4c02e8ecd2a560bd202ec057096e3f6425c8fd108aa137202bc05700ba3c342bb8fdc81bf037403d953080af01747868fd300ae0464a858fd480af015c7e780dd00f6446202bc25b00ae387c06d8ecd008e0164067803b01be1f2441c80fe84b7015c70f805d1e1a02d4a8b4057806e011c06e8059005e169c3eb805701be1e947e784031fb6086410f82251f3e3dac7de819f05c206e42ca942680af017478680b51aa654842d388330fbe02bc6de805701ba01cc02c802704b602947e68fd104ba0a041ee951b1f3e004c0ed45a780ba3c3406e807b005e1f242e380b51aa6059c2d345c7819e03fc01b88391d9a03a407385c69073011c06e807300b2009c0c1825b1b7a3f4405283f510720f722e3c0ed01f203ac02e82f59e1a05640ad82f487bb03e41ef95151f3e49342dd82251fb5017602380f901ba01cc02c80cf005e04540bb8ecd01d2039c06d8e1f006e01747e980b907ba1e943ca87c9105e03fc0bf952b1fb23f346de90a9050211547cf924d1fa208941ef85bb1fb5037e01d83fb0f49037606e80db01b23b3473d80df29c5134e205807c87bb0fc420183f51fb63f446438c8907f610047e78fd5277e171c37342f5aa3a3f5a12dc1852975037e06e80df2a3e3f4a06fc0dd025e0bd4a9f8fd51f9e12740b28fd681bb0f74892812901be3f5470f84a11f9e037402580451fa236f420380bf2a09037670f83dd01c23b3489280df1faa127c7eb84d304b63f6c202805901ba00dc3cf87ad02ce52d46a9512587ba037c7ea8e1f1e1a0384766849f1fae3f740bd85551fb103761ee80df1faa387c01784a1093e3f3c7eb80dd1e1a02e489240dd825254fc0b380dd1aa50f7606f8fd51c3e54e473d825b1fb6037c7ea84d31c3e449c1ee8f0d080a54c48938047006e0164067840f1fa602e43ca87a50f8a1efc07f80f10682))) (q (ReplayFast.packedGroup 6 0x1b5c28e47b78f6e1e3aa09c5210362073c883cbbf205f1be41e595d5192f11f464b47b78f6e14bc11b86630f821d8c5dc86d10eb204f450b8237296e4b8c5d4847d0a42107c2838fc990d638d643f883f24b51ede3db8e278a5e4f726afc64d2825325e20f85068f6f198c11b938d192e09749ae835b2b7a14bc3e087630f261b243688759029e051c71380f702ae057403c80770266096412b86110606332c13c82770ba6537471a8dcf1abe3c9c058807f012e1edc0504e35ab9656cc817849d2041389e11b86630a5e1d8c3688759029e1e4c3e094cd1c4e09e413b911f1c6a373cae895af0ab615d481981811e4d38d6ae495cb0bd238d4275873911763c8e43f95b89c6b3c8c71a8e2f285612747154f238946127c817942b2039389e29787c1046e198c3b186d10eb2053c713923d1f8615c47e483a51c123c9c79184a30d1e3c84a158f2a9f933f1470e95c92b96128c2f48fc128563f227e1cfa1074a3824793849f1e493e867e28fc3093e3872713d0091c4e5724ae584a30bd24014a15900c992f14bc64b4f5ba0063efc1d28f1e996b1c3c9d29574992f08dc33194b70f821d8c368875906f604f464b828f26ca47040a78147029603dc65a952d00f6086c111910707aa09640ac8f5b2b960f2c80f83a31e8d3d6e2f48fa1206a0e8c7ad4fa19f42227443195b987965042a96d1592a59441e03d822307aa441c2f495cb21a9441e80690590a42570265ac39f271a2ef456c834d173611f439f89ef2b92107c8048cb71c62141c16c8869240232d43858b7d220e2ed270fc64d0bd23f6ca084c97846e198c3b186d10eb204f43e094b72306095c0d88303247248f4971809b02ba42a464b8e1f052a2a4453b8fcf8a4256e270fce1f07963f3a7edd4150d253f3e326938d0b3e218c44e8fa11e2e3fa41d183d5293e3f127d0c64d2b9617a4349866b0a4229da70fcfd71c3e572c25185e91f9e50ac7ed4c97950257245cd82950cd6194464b8fa11b8a099464955d78f4e21e2aead4350b3d57365df94e92b99574e1dc8648aba30ee41e955cf84420d82adcc6f90c9a17a423e83cb083e56e42cd55cd879614847f455cb8a422eb2ae4c521173556e6a1a85069d2319ac3494dd99bb23ccc0be8e90992711f4290841f192656e2ae3c49f1c3d571639f8c3f2b714b661dc83ce86fb4b641be55c39e1e15bc0ab8e219fc63884787849f0aea3f82ae0cacf069a2eb2adfc70d09da1cdaaded5ad15d20d0459655b38bd256caaddc05307d600ca65ac47b0e1a13b465a87370ace32ee65d88b2a31b074c8c655b9a2ae141aadbc5dd1795215642a8898ab6b04b408453598e4a4d62ab2d5650a2932ee65d8cb70f4d56ce2f08bb4ab6353a437355afa05a38c4250901e996b11ec38684ed0e6e32d465993a4ab5b0d341a48aa4ab5711f428355a9aa4616b4206947c87830f042474e059dbe127c70255a7a29a13a2a3ed47d0c1e16b2ad2c4fb025a04e419955a389da3fda959c70b0cce17842df92b30e69568639094eea887510ca8b559f916a567639f847d114d566ea8b87352b330d3455155978b5e43442da559586c20bfa711cff51c4612847f451c38a72470aac9c5370ed54a368de84830a664a3446a5591844a563e2068610ab1b197435852298ce61abc914921ca8371b24a0d52578cba1abc2af956f046a495aac5c2c1038655eaac4c12b0211561e0f8872527c20cd42ed833f0e6956169ca810d024e0bf2ac1c0fd0a6a3af2943c545250d560629585412ae155fe2f4828aaafb1c5486090f522c6188c884557b847607ac0d75579a45e230c87a90c10de6194c8e883710d82188c8b155778ca61bcc2ce55758bd2545aab9c52b2add0a2e335828aaae355bc11a82c5038606bc1ca827103c64f7caae85150d9e4e62ab7c48b2252145c28c848d085200caab6c1ef035d122e24584270a29545e3879516aad70104036803f00d60d8417c5569a7320beaab3c1c3035d55963708648aac7064c2bd55618c9a17a443f888f282210b4348555daaba1b9428a555f85f24f7c128815d0a35557628c85150d9e122c17d81c32251556ea04870907425542aacc6770a7e1182aabc65d2aab08dc1295553849205d2aa8c5e927534ea44f0554f82fa09a2a04c6690c9a27842f49408aa9b0d04801480783b2201c919c5df2465552e11986670bba46042ce869303a606c41478fd3050955261c3874f118643d438a91090c4649faa9fc67904660a8432e82850606094aa9ec8c32a73188ca8555378466197432450fb8a6e05048bc876b0c46188435f90faa3cf0a548f3510787da150c8839309235554ce33785dd05154b8e29592e2aa631bec2f49514a2a319742119150aa5f0e741cf8237029e0b243ac552da6ca0aac07b819b02e923063b0863511815116a228692a4ff49fc8b1520b88ea482a99bd40723624cdaa95c5dd246554561a1870f0e69537e16492a0a767163c9d942418e920902883c58f220d4a3e327928e80030fdc00053af840a537a177c13105dd000e0258002a24318c4890525182464eba8c4c05324a121861c29514908f1bd4430428b8c9e0a2a314c4ed108d0dae314836a8a17142c8c453bb8c3a4eea9b7c71b26dd206629b8818a4bb1be492e55278cf6549aa94c66923351e1e32d878680230fdc0084f9f809e3e7aa72c11d29c9) (q (ReplayFast.packedGroup 6 0xebc5df8197032a0acc15a92dd047e1b4401983b90b590ad60a38a2f145608dc1cf8377056a434c0e291aa856b28bc5158dcf02fa3a2419585a723550ace43e884f15d62f4c3778a2f145228b41ad949f060a4dcc18e912b273e2f2c2c3870b0fca1cd496b82b3056a0b642f385e509da12ac3d28795078e1f243c880ff013e35d26aec14b046e2f4c575834d1526095c91e8161013602942908261201234f679383a51f8909861ad9373063a0c6c6ec8261103b3c5c6e2817d1cfd09861d28daf04c23c1a008c2c32542002c3c5878d002220743508d3c9a8b455c64b4d3d827a28bc51592e3175e0b0c11b91fb177e1954a09881f1a53057412c481d80161e343c5881c903f148417c82fd03621c0c883481d827a28bc51592e3175e0b0c8fd955710372efc32a94128f6f1cd43858bca802300448f7438d89da2e4206fcbbf0ce6177c5e5401180161e2c3c692a3027a197411b8749029e0e7c5d7831f083e148464b886b10fe20fc92d8bbf25d224d499486032591002e1b287b70f1208dc6a2828f01be1ddc3b9839307223c2c6fd92a3282e494c1a48147002257a402d90a905ee39e4147811105a60ec41c6881b103a1ef43d8800b1a6104460ae82f104a1002e169828f103e05841288d29039202cc04b836100160444078481f903e04e41b0807b07aa34f46bc84a31ab935e66d481891cd134f67ac84a31e91207e40f8d3d093e35766d781891cd934f673581891b59207e7ac849f1ea90ec66d28e6503123cd217bc3a51b1100469518147051e08dca0b82d306ca407417b85750ade15dc0cd819902b2055c85481071af2383476e838d080e0f4c40d83b1105a207c819902d0022409240fc49f204e10c46ae42f7851e08dca0b92a305860b4c3a483651e3a315c1c6881f1e0a38240af815d1e4e094469e82f70dce10cca748f209e0b3c74147803701da0be47e1916b0ace15ac7828f2524b20124100811f09e21e82719c0e100b537ee147835b2b3238140a38377203a37ec0ab913d01ee57bc7864dfb828e0d6c11b8749225a15d42b7819b0332056491e90a9020e307c33087050dce53a476e8d799c6637ec0c48d78a25b0d6c78e8e0918ae3f0c2b381611e4a095c25086611e421c14ad84fc39f8605d4a6b809b21523c3280ec3a5201605fc0c08e852be2372a702d2a105a23b64702913d01ee04bc8034e05a5420b4489685750ade15dc0cd819902e6041c04c80a51c0a577c76e952308b93b76ad7849f09464072702ce051db944b60b58ec11e52026c04c8187014a368a76cc3a51db13c2e593829514a1037e9b991ef1a8a0a3c3c4835b2b324b7486695ff1eb61b6406f923c9bf32b8c14a8a3e9a8b35146bbc547239535163c495fb0eee1dd41c88d45027a051c0a783771bf247849b29125020e3c2c8a68f0d2bea11f46ed8d7702be1484749cdaf1cda06247ac4d779e1a376c169836505f20bf40e4824904961b3415581751a52447c053851f0ace1074283886f10560eb41c6881b103a1ef43d88097001601fc89680f11aed376e1d18d899bb63a4c0c08d889bb705fc0be8dda9e1b3744786514d8336055c15581c905f13c2eafd83910f121ddc3ba8d45028e37e49b28107224a478411b95991e163c342b7857702b254b410d92db04b138be715849d1c5d3c367948e630312368a785c7771ba3374474581811b0d37e61bb814f028e0e443ba87730eee08dc3c483651e160b4ca0b95f31e1a0e3440d87bd2bee37e4afa914d0aee066c91e90a925b545368a68e0702be148478b514d85a603b408e82fd01e21b3c0688e610b82453426f8f15080e58062508f10abef57dc73cc15925da07241284df99bf239e2785c7770f120d6cacc8e792be637e62b78f0a9a8b4a8495193f70dc60b441ad95991a8a4d9407b81071bf2401c2b7952d02e601940368099049a00cc210911eabbf38cc0c28dfaa00f3b0479481851cc5383678e85750ade401c24f90089bf34a8416892a326ca03dc37193f7032605ac01e809b049a0aac88f806523553516acc835b1a8a3c2c2ba856f033203dc7d04d45ab320d6caef4d319bf238340c48d769a53351469481891a6157ee11b878923de4b74866944105a23efc1ad959926ca44946e680f7020e57ec7438189203157eeafd8e28abff158c7ad55fd8a8a4d4aafdc5550ab6405cafcc49f20293efe1ad95991f7d57de02d95e9215257b2af9d5f32bd757ac02d81071f8e01c40c090a91b7557ae7ea95eb2bd242a2afacbab06922c42af9c3a31fb205fc0c08e7b1b7a57c608395ef80e242a2af6d1131cc206246d055eb9fae05fc6c2c1811b0953be7fd817f1cfd39e67e394ef1cf23f540c48f0b28f636eaa77d4d7020e049c7d051698e423b562a394ee9ca70d240ec92b29b2b36540bc817702f63a048b48dc69b2b3b540bf81811ca636548b4d169272157a6039807106c13b2e7658fc72bbe061c7858dbb2bcf066c04655e58bc21a4aaf1d5df1e155666acc8ae706822caaaccc3492b31571e7658fc709fe3f12710c5471fca06140bd8e7d1e1e15bc89e8e209faf3f1c6e3805b02fa3a027eacfc702fe39e2786cf0d0ade3f5c786857502ae571c7ea437f847a0dfaaf0c5170a321b94323875887bb0f747ec55df9d9605ec7e355dd959a0d345d555db979a57665db85df178557562f48bc6a9bb) (ReplayFast.packedGroup 6 0x6149ff8e7e9e0b571c7fd805b030a39fa736c6830f161e2411992471e92505c78292451cf23f5c7aa8bab028239b27aad01d164e2c440a08f54a03b1bbc15b870f203a2e9c5db847d0282148464b858524f140767aa81411e422e62506c013001628327ebcb6316be2be47908b508d17148464b886f06ba1944387868b25993f0e9598b589f434d0459d4a0d827a1a0c3c587890466505c9238a0d0e823d247928e791cda1bbc7aa8bb7174e1dbc2908c970b0a11f415b870f24f13d567aa8b991e422c427aac6ef0e8211f42908fcf192e2c6c4378799056e1c3c1ae87e50c4e22da736cbcd17762eac3288521083e325c1e58e6d205d3d26020803d04a13c9629586830466491cac088d09e431bbc1e595751e0f503ca084ecf8a8214ac24586091636257c64483cb2b0241ac3fa86069cf3151c304468b8a42325c434847d0dde1d041d0868b0c4e0d9c90046098d060e543044cb58b0a1d0415b8cb48d171bbc3a08521083e325c435886910de21f41ae88b70d861b04449868b0e6928363418b6312fa2d7c5a886ef0ca217a41e58fcf0b362d1c43f85412b0222ec304957515f1004e0058013141939ae23e81410a42107ca8d90c29ccb15046dfc52b194f108c28c45c988c617242d74a0d8f121e2c5068a1f14362d8c5e692530ca23c146df8bab1cf22eea506c7891cca28347678e6b194d3b3e3c587891426283c7828dbf174e2edc32a8e79879639e2735c66b1cca28343c48dbf1cd6150429585190c6a191ca5b8f051b4a279a6dfc7450b1a198438192e9126a073c20982511fa64b2404d9423011a0e5c6df8ecf030e151c7f24e6b8cd608a43c4878b0ca236a423e85210282107cae24a0d8f161e245068a8b194f24344858f0514ea05043288fcf0a42107c53f8c9725d2073c43583c51cd528363c58789052a284c5078f05174e050414a8a0d14220a4414982290dde0b4c2908c9710d221bc43e835d21864cbc1d086c1057a1cd439b85db09e213cc49a879f194e1f4c32a8897205d3c162a0852b0a3255bc0e193de9cf31d04290841f028234f464b8e6d836221ac735c251107e4b4a732c78b0f122d7c52f80e70cd625fc4be86ef0e8a39a4328858d0e064ba449a81cf282e176c11c82350d26513c44e8af910fa545a009c00b002538267348771a5d224d499483bb0b91004e3c4878b00262d8c5e68a8f045219ac3c48a1b143e38242a0852b2ade0b143b84e098f122d8c3a0878b179a04f45d58e090ca22eec290841f0b0a35126bcc70d260d004e00985410a56122c09e87890f1639946bc866b052a39ac7368229067e0d2473c83711b8a20540e7888f0ca232243494e6d852a19ac24586ef1cd639b473ed2e90b9224d2736c6511cd939e62a0852b09160cfc1d18dc52b8601040e183970ee644a4160804f00a20ce2736c229052a05247368295102a43d43f6882310720ebc04e81811fae3f92736c2290cd604f41ba91530d825114644c5db0bd217844f389e516362ecc89487210cf63222735c97d12fe55bc11a94171cd336945a84d7989160534486890b1af13996245814d1426283c6bcd12911a61dc60e193df04a214540ae86cf0601039e5af829514bd004e0738789248a04f43c58e091af236a419f8dc5008206c43b880130a42055469e802b003e0264325940a8ee314843b84d79827a38246bc8da89c134ba449a9417082608e41e78dfb805e05526bcc52101d220941d48771994e325c7e7886f16be2a2c1ae934681d3462c64b40e78f12491409e878b0ee2089c11c815501c2039c06d82f31b5203a423e833f07420e8c2908dc5281a570c0d886c9072e34f419c86130c32074c283886b0fda099c3288a8a85e71c0c98f40e988fa1dc411c815501d20384321813d0f161e242908dfb0a8e35e430c850710de20ac1798e7d2b8605fc7f242f3872e0ebca118fd529de0bcc0b082509bf71e243c58521194e37ec32a8d789bf71ddc2aa85631b591dc63c58789282e1dc419f83a1074637140d88da9248a04f42908d3d0c96095c0b081591e2d37161288d5d82ba0be23b8d4170f161e243a28dc504ae094c04d809902c205740ac8da92152055407080e90a4235743bb855b0ee236b47d08c952a0137163c587890c9636a42a38d789b5b0e9479f4da997322e9c53a866b052a36961e58e1e9af3491409e85211a7a06c4128809b013205840ac90a902aa03846aece93074a53ba69ec41f192e40bc435886f16a22edc53f835d0cd608a499786c31125329e5db829514fd1ede387870b165e00469f08bca8017004400582a10f6d31f631a86ae8f6f002c3c6878b17a600443db8aeb18fa34f41a686ef145e28acaab935d25c6329c65181b1165e2ebc387944c9a7b4d741ad4c7d97a62bac1a68679047a28bc515874926ba4b8c1ad8baf0cba095c04c852118fa4a849fb86e305a200cc210953698fb48f40b08d3c90370e9479347b780161e2c3c68011047a28bc51592e30f6e2eba3e4c521205d1ede1618759027a555ca0b881a8bcb1c3c99e43c78bb617f43db43b997220ad6391921c8023002c3c5801121950ace6518c7c802308dc005878b0f1a28bc0a38a2b029645ec32e801125c62ebc6ae86992246107489282a9054e1a94147813d08fa490c5e98aeb069a2a4c2908c9710d621a4437879910fe20fc415925b0752))))) (q (q (q (ReplayFast.packedGroup 6 0xebc07e81771676365464bc52b21c518a6073828f0f122acc1a6878b16be4d9452f91c10cd636cc6a28b47192e148431487770aaa405a314c6810f121e2c5af8a5f0cd60a3c73486610b1a14844bf897d0dde1d146098dcf0ade15ac786845d08c203e41eb83bd0c8e10943148b3b020a00cc0e28d3c9b9f40cc0c38dce992f0a3c52f866b1a8a2d1c3908a5f0cd60a3c3a28e690ca214842c68661192e21ac437888f10561a4c1d785db0bc22d6433d85d30a8e3b54609832b1ba136ce3c593650f120a3c1a686ef072e2be465482af0e1e2edc76d8895168e56744018825062205dc1d74bb7a24a3a1c2ba856f02ae405480b849f1c51039e0738e7901ce1a0c3c48ab306b62be46d9813d1cca1c3c157834d0dde1e249228b4708fa2edc4348c558a4221ec0c2817b0622200cace8cb70ade31526d9c78915f208cc341878b0e8a36542a0852b1fae36a633084232ac936563778789248a2d1c23e8bb710d235762908c96976f1c3c157834d100a21f42f292fb2446545c6548b5903a6176c3b985d281cf1e24559834d0f162d7c52f80e71fc219ac2468d45168e2edc7108775027a1e243c58b5f14be19ac6a28b470e421d1473485210b1a198473f8ecb0d9e4e4c6ca831d011a57b42ba856f1fea138c7824d4592fe25f4377852b14a208d469e81c51cd134f616581af2ada074c7e14bb794be19ac39086510a42325c435886f111e20ac34983af0bb617845ac867b0ba61fd418d832b1fa912361cb8fbe81271c3c1a486ef0d06545c39b85db0bc213b45ac8b3b0e3a174c2a282710f09004e009878b0f12002c7048093053a12345e68e790e8a1a0c1198a1f143640945dd87411656322415b8bab0282286450e8bb699131a0c2a0852b2b0255bc3c282c503861b246444bb78796193437c858508fa148420f850710d621a443f883f109e48042cd8435094a12ac38d85ed080611a408f8058891b002c246801294a31504ab7448d812639e40498e09091a08cc341878b0f121d148168a51112a284c507958094a31bbc11986830e8a409481685410a56225428b84792ad656044b08cb513cd1236049829d1c121e2c3c4848d0ede0d245078a1304661a0c3a29025205a2edc2a0852b029a122cab7958107961e1446983d303861b249cc9010891b024c70482330d061e2c3c48745204a40b42a0852b09160f4c2468a5111a132269cc941a94a30524295854104ee294403580632b012946ae781071e1a15d40ab87eb9dba38bcad7448d8e8a1a0c11990250a8214ac24583d30692258476740938f123824147878b0e8a024c50f8a1b179a2a3c33582290fd61944246872105821dc45dd858511462eac2a0852b112a41acab7851703861b3c17d48a38e8205043cd448d872e123444a901c8fd71e2454782290f162f343358741051e04f42468721027a1e2c3c48bcd151e19ac50d8a1f0e8a19443b88bbb0b0a1e6c5d5852b11a21fa63bb906b2ade55740e18d5d1ea91e6e290841f1a8912365478229072e2cac8a988150fda099c0ec8bc701d31c7476a40938e8a2944390878b01261dc43c48e0901d212345d3852b1b662252246ca8b04521d040a08c8881d329443908ed50126294416087210f164d943bb80e90a56146483585170c6a191c367848d296e0bec88381c306720144ab740e98eea1ddc3c4874514a21c843c580930ee219443778e090e820a3c6d4847d028214847368d3d0cd606c473882f901da3bd42b7856b02d203a47aa8461013a4e243f5879b109e228c25387310d2503a66d481411cda19ac14785211dc23b040c0938901d21fa277acee51dbe0e8c762857503363bd4155873104463bea738cda90282088415580c1204d024e3a28a510e421dc409e87891c121d043c58093151608a46448ba70a5623446d9ca0f14261ddc83584232ab932265db83cb0caa161454586ef08fa148420f8c9710d621a443f8893109e166c33784a50bb62f0c27693411711024e52887211daa1d1452887210ee2449416083050f164d9470487890eee1dd4049852b0292122c644906b229a441c19c8f0d1bb6085415580750c223d7c6d981891ce1441e160804f065604242a586350c8e52dcab3956ea0d70b04110831b055601a4030956f205f08d4ab340938ca2449409e8741051e36a42908e6d1a7a19ac0d8902f067e0be4079815501261184233869501d2226a817c6510e8204f46d485211a7a06c481382ab06aa453417c815f1e4e373c0c09032a04f026c06687410ca236a42908d3d036211847aac6350c8e0962736cfcf14fd29463c593650f1238241cb95cf14a21dbc1a48e6d26ca44948a68e8694a31e2c3c48a511cdb22549b295cf0e8239b47aa48958a8214ac44a4a51a24a4d94ae7914d1d0e0d24528866b26ca573c1478da51cda2c6a743cf1f1b9a06040be90192bfa3a1a704c78b0f121d147048683046639e48134e098f161e245af8a5f0cd62d8c14787451c124d94ae78fd71cdb4ba449a91fb1cfa548c1e691f9058a549a704c7211c112836119902480272834009800b1cd940b63a090251ea9409e7eb90258b1a198497495d31cf940760a08baa9ff73994588468b82821a2a7f0c78916c61ddc2ad85451fc23c162768b3a9cff1d143c28e7f0ade578c78293ff00b53c167828e8102ee444a782c18502f6398273fcffb1e0a) (ReplayFast.packedGroup 6 0x34f4009868714821e3a743c685084614fcab7823b2ac9290633187c10ec61b3c9378ecb1db905ce7438d3d1a8a004c343878f14820d34a9083850562198c3e0876315021b3c2f48efb02e649bc53b4a41948219ac6d287c115b13efe0bc83ac9ebf1c942eb4f37a7c22e8a785c6ef2b7d3c1e23d930495bf1bbc56f4efb8dde3bec174849f09463c1c39c4efb8dde3bea782c2e9093e1ce277dc7fd0ffe21fc45e9411093a1ce277ac685217932ee65d87349d9f1c3439a4e8780261a1c3c78e871a7a351415986630f821d8c71786cf1d9e39949378edc9ccb0d341c2900920b239943034edd95b205cc5674ecf80261a1c3c78663051e3a1c1198d3d0f82094c0d887630d9e0acc7178d4524de1bbcae4864d0b3a220c3ff8ecb070a4192765c521159d3a1e14a86630f821d8c54086cf24de29dc29081729cff1f6c0ed4e71827a1462736c72503e20ce2734c53f0a3110ae21588909ccb4f84ac890b29c5f176c9f095b29c430f1407684aa9c3f0e841d38f369c131a1422d4df98e1a45526a2c0130d0e1e3c331800b1a8a2d246d9c5290ec61b3c9374d95a82a1a426a2c00b00261a1c3c785210a5e1f045a981738c9a11f4377841f07963f3ca08813d11022104429843d09560254076817299830b0497489350ee247eca68872521a132d6a718d5c995b1fe4649c8130a0e32063129200892f21f465642b380261a1c3c78c811a7a56b41598aa5070a0d6c29787c1163a17a48068b1d28560f2c80242b3990234f41ad80132b5a1a1c3c7800b196a08cc15b87410cc614bc3e082b30362094c24b9003070a3c8456c4497853a14bc3e082330e1e533433187430d0e1bbc13882790c92324cae895b30c0e545c6609035204222d424b88a685671c3c3a086ef1abe2b641c29065056640243ff8491117a1cda65ac35b2b5a1bbc1cc9003070a290414a866b0a5e1f0480b8ad9196a125c70f4d3d80261a1c713878e995b176ca8b4c938cc614bc3e087630d92174cac785d89903002c0098afb0e1e0d24343878f0dde0e6c29793dd156a0d6c1578cad1952405c3e08b532a6222ec45a887f114e125ca084c518e2e480261fc8ad0b0e1c2c3148812985b4ba481282352a4629325dbc1d3067e0cd256fc5870e1656720eac70f06921bbc2c286550796229c3d393d3104a22d441d81d5075e1cdc9288434950f161432a8263a7a6098ca1d4a118bb624d235ec2c5205d152e23e866b04521d043288d5d0f361af436187f8891b19ec38e85d286d713b42534093844e224a009c00b0026024a077c0db01ed024e3c5878901262d8c077813d028239945d540ef95ce0ac43a09367102e0d743cc80ef0d0608cc73c8ae70dfa1d145958d5d175615042958da91776161421185150a9611e45c6871b0d8d03be5739367102e1e6440a888f0fda2f345479253045219ac41c809d0d02151c3288d5d0d2a2eac233832881271e24049848d06d603bc1478c9301de1e2c3c48ae31cf224e449d828f0dde0d6cacc920715461c3c5088acd0a8214acab78a87117a547c13b88d0950f2a8c38786830dde1cdcacd84ed0bb617845608adf0e3e07b42e94a1188fa35743fcc74110d221bc900835d092b189c1ba40ef8f1203bc1b5c13d028230b41b58e79027a1e247fd436b870a0ac41a686ef0e1e1a2c1d581770622200c40490db0ff222f488482e90e6e12541b5468b8e1e0e14158834d0e82209c412862921b6189c88446298dde5122077c2330d060974377878b0f1218a41a682b1070a4d9c40a8813102e43d443f87fb100a21f43cc882320ca0ba41d483ab016e39e410380ef00720d34377868b14221dbc2f1870f2a2e101439b468b81de0d3437787450d16357458885410a5636a458d85e92822128439c468b8e1e545c0db92228c5308cc3418ae31cf21d141ad9599240e2a8c3148acd0a8214ac6d48f2115ad18a638787410dde11f43458d5d190249e2246c0930dde1e2c3c4848d176e0a3c61f813d028231441a688610c522a2c2a0852b226a2a1a628cae3147e2b343358c509937042419c4c3f851e30fc649c34d070a486c9b34c3f851e2b8c51f866b187e2b34628c939127614ac52882350b2600b401485410d02108c28c91231b4a198456b4c3f845219ac3a086511aba1e6c43786c306ba4cba5dbc78b0f122edc09e8141185a0d347328628950f14ac1a69521150e24344858a6b036229443868d5f038a29fa616ce6515992ede3a086ef0f161e245db852b185a0d34158838526ce204c3fd887d20ca0ba40d88a871426283c5288235059655b45e185870e16511c9004a87869a14aca90890d1216294411a82cb035e55b40e992b3150d30b62958ae3127624e451f8df90cd6294411a8da515ae19840e28252976f1d043c58789176e0d34aee8ae3147e37e433582290ca239ac649879b074615bc6284bb78f161e246168ae3147e2b346fc8bb70cd608a46408651114530b69b388170f3235743144bb7a7261c843a0878b0f122b8c51f8acd1bf219ac11485471daa0c7432888a3192630fc64d8c2d0ade42a40bf95ec891b1e2c3c4839706b6566469e848d26ca2edc76d8895028229d44308acc9a7b3c2c0738df88c532e9ca908a7481cf0e14aa640938c5239e407386290d060a3c3c48ab3069a1e2c5af835b15f20abc3878093116622f4400882b0622)) (q (ReplayFast.packedGroup 6 0xd34073886115261e3c7e2835b0cba1edc3f88bbe845f14fcab740df81ce004c117878f01be0a8480840df80261e3c073822f001605cc69e87410dde2a4c11480df07721a6435286a9126a2efc2c283cb0caa18b45e5866f0bbe166c82c9051085621e2316c7250ba2548c1ce903c87730e747e640df8016004c0b98d3d152608a43c780e7045e28bc51587410dde037c34c86a50d5224d45df83cb0caa0ee41d183d9175e1f942cd887f0c5a22ec36082b30e662e44275848528aa14f4ab785150af6070c0ac8f548c5b1bbc2cd887921ea18b41598fd717211f963c78a2f1456177c3988bcb0e4a48740f7956f073a158c2ad8f3c8c5b16143a086ef117622d4459887f21b6166c1ba872b027a1e9ca2a847b17210f6619f865507960b04377847d0a420f641b48d5d103e21a4076884f09550f66290847d079616143a086ef1dba1cc439584a510a61f921dcc655079628bc51586ef07b22ebc31688bb10fe166c2ef8bcb0e4a48740f7956f29ce0ee2316ca2f14563c2c9548b9117961c9c29e921d03de55ba1ecc65507961614290841f07722f2c33792a910fa18b21dcc725243a17440f7952320ce4f4480f40df8016004c0b98d3d04521e3c32e80e7045e0b045178a2b0dde3bec5df83cb0caa0ee419f83a31d962ebc06f859b10fe22ec1598b91090a14f4aaf81c32add0ee632e82c1145e3bec5df865507961bbc7f08bbf079619745178a2b0a4257347f18c951f8a32647f4831f06aa0d5ca15950124163f4c357422f80262cbc3c7822f054238ba117c013001605cc69e8b2f056e1c3c1a4878f0e821bbc1cc8a93045208bc5d78dad0d4a24d45df8585100e2f2c1dc847b21c62e421dcc70f0dde1e9c9e988b303a63c2c1dc422f8f1e28a4516847d0a42107c7f181d50d4a24d45df40e78016004c0b98d3d1a8a37e4073878d045e0a3c1ec45af836241921ecc3850dde198c3e0876317721b241e5865507b22a3411990210b5d0f6632a83cb0b0a285450b838505620d343a086ef115a0f6440a881321ea03b443f884f10fa18a4411859b0b3e3c2c95486bf0e520eac2ed81b117162f14252819304a63f4c2e8852102de08d41f59129175108be1ad822e996f1bbc3fd887d0c520ba439b849f196d08be594838507365532073c0e700261e3c5178a2b001605cc69e8d451bf20a3c32e822f15261fc45df87b7175e1d1c74347b780261e3c00581731a7a0ac41a686ef0f6e32ee2fe83c710032f2c56f88b48f6f11f4009878f0cf2197400581731a7a0e14158834d0e821bbc3db93e1224e2f2c2b8855f08ea161c56f86c7116a1ffc7859065172206c439394370b611fc611983850dde0f2c32a80110b5f166c44187ff20ca109e0d88252845f004c3c7865d145e28ac00581731a7a35146fc8385069a0a3c3778229115a2054409887f0ff621f48328f0b03622e441178bbf078e16bc3678e6b175e14f428a848b0c7a32ea117cf0b17221bbc1e586550b364aa42ed93411795039e009878f001605cc69e8d451bf20d6c073867904ba2cbc1c2834d0d160eac3878a2f14560ac414786ef0cba08cc1178bbf0b1a1fc45d787470c92109c65d83c70b8f22d44598801062205dc2e34cbb8cba449c2af84752ade0f3c0e285b08fe31484804422f8e1e0e14158834d0e821bbc2c283cb0caa18a4409883d22124b34117813d0fe22ebca2a8b9108f64e9478547f18dde11f4290900d0fe232ea073cb2f0732039a6a2d3dd1a89409e24286e6a043176c2ef93e117893fd65dc90472a4650ac85990590bbe2f126a2cd45051e004c3c78ff520222a4a80ec0110b3621e480ad1c721ea42ea008c5db0bbe0042808ca2f14560b04377865d2b1608cc77d825704a62efc04a81b1079619542cf888110fe210445d900d175e037cab782b30a7a2e42806c52126c53fee5178a2b05820a3c37783a10cba08cc77d825704a62efc04d81b103920f2c32a859f10fe22ec78592a917222f2c9f090b3222e06641ab80f5020613e409d4ff580261e3c5178d4505820a3c00581731a7a1bbc114865d1df62efc1e586551fea39ac5d780df0b3621e443f90f511760dc4159813d28aa2e427fac013051e35141608a2f0f1e197477d8bbf0caa0f2c00581731a7a08a437783a507423b2c7f0cbaf01be166c43c887f21ea22ec159873517221b047ebd40328a93b2e32a83cb0dde14847658fd59dba166c1b488791f87471c6ae4efb8e064ba449a81cf05e647eca68841304a2026c8954edd84521bbc1e586550b3621e487a88b69d97176c49a8bbf0796177c5e586730e4a449c2e885772a463d1a6a2d3dd1a8a0a3c0098e2f165d39960bb83aa9c5f002c00981731a7a0adc387878f0e821bbc32e8233282e094c5df81b10b0a0f2c32a859f10f221fc3d388bb08fa545c06f8bae9bf32bac3c68ae49a8b4f74005801307320a3c0b98d3d0e821bbc5978a9306921c3c15b82291b5a2ebc2908d45208136b615b870f06921e3c06f9517116a22cc86d880106ea0c4409e945501fa2e4206fca2f1456176c49a80df24ad3516597847d0a42107c80b8dad150e4bb45df8225126934f65b3878d16c105ce00986870f1e14bc0b94a41859a00ca159c6ef1bf105ce6a282b3002605cc52086870f1e0e14158834d0e861a1c33187c1046652dc7178e651df657244f78e869483) (q (ReplayFast.packedGroup 6 0x12d63b88a5687b31d145788a430b1a39f497486610d0608ccae940138026002a131c5e105150516381824080271bd432785230e9a233c41588c3238e05140098263096a0f6473c8a950a9621ea1ecc6f50c9e148c3a688c910fa11f418283492a2e0d6c78585db0bc20f641a544b58dea193c291874d119e20ac46191c71196223c43d84b50a970e2c1a6817b075512d6519828b0bb6178429a834a894f0d341d443d986921bd439d838b194617921a5caa726822ab2131c13d0dea193c291874d119e20ac46188cb10fe232423e82372882433495093f706b61ddc3ba8393055a0b4413183d92b720d2a1ecc38b069a38141d4434b9536245c48991ab22bd098e402873b06921c3c3d38311030a32fa0a2c6f50c9e148c3a688c3238e232443e88cb10fe1d140a28683046640946ae813d2546098c73c817284c70d24aba95171e162ccc2ed85e126822d2a0b9d5b915e1051637a864f0a461d34464887d119621fc3a28013027a4a8c0a295b914ae1c0c49a86610bb63304a8b8a42828b04f495186f50c9e148c3a688c3238e232c447957f0516176c2f08935169621ec9a085351665004e37a864f0a461d34008cfc31185002e009801100161e345e940158b0e3142005c01300222f3c005801300222d94131817315d20e14158938d1446289c3a1852f028a0054548834b096a0f645de865f1d0d0f661ec9211094e54e443c44b58022004c9c68ae9028a0d2c0058b650a5e005454882b10e822eb4ae584b50f822ef225ac47d060a16141e583d92422129c43c88810cce471c3d3885317921f8c43d84a507da12d45c7434b8a5e002c009801116ca2ba41c282b1271a56f41ad8b2d0752209c41287fb21b60ba496680ed1c1a04f40c9816e802b2ba41c28651144a2884114866b2a4222b419f95bd0682205487a80150fda223c4118bad04ce1a541d681d308ce064c93784230a7e438c37286d70a3215eca798338828b14bc00980110ca2288c5138743051e0a5454886630f8208cc1298257177a06c404a83cb0b3e2204420900d1d0e2eb20a1d0f5264d005620f86fd0ca21d04114866b2a4222b42a5834b102a050c0a287ed1126099c2c385890b16077c3f080148f6f04f4345479b859655ea345c4231cd11a260a08d5d11164d9a2e3c71b2401166e3478434894f1be43288fdb242110ae255900d01da02540b543d98bb617749f08bc8878f0f2c37c8585083e1484328887f107e224c90886890869098e009826306e314bc3c74263a7ba05ce009878e81cf03b425340df84520dc2008c0df0a5e037c2b5800b002605cc69e878f002237e41a680e710c22a4c150842b165e0d344308a9304c60e14158851f0dde449c2958baf07b232ec5df40e78026037c073852b175d039e0098173002237e40058d3d0f1e0d3406f856b04c60a3c89383c7115a2a4c28f80e7070a0f643db8bbe878f176c3778815102621fc43e9211078e2efa131c38505620d343a086790ce62a4c61f8bca81cf0a3c1c282b1069a1bbc597870f0d16039c32e83ab152619e435785db0b8e566a0eac1770621039e15b870f06920a3c11491091026201443e830f2a2e07642ed8bcb0ce6449a008c0130f1e037c2b5856f0ace147c00581731a7a14ac5d7801103aa039c13182a10a3e14ac5d783d9177e19641608a2f1df50f6637783cb0caa4072131c00b002605cc69e80df0a3e14ac5d7856f0ad61e3c008856703aa2a4c1148e6a81cf11f43c787410dde2cbc1a4870f056e0ea441380e724020a8464241d58f1e1bbc32e81d504c62a4c33c82330542449c12b94170bb602545df83cb0caa166c1b4d42f2019098e20f847d0f1e1bbc13186990d4a0a9c1548935177e0f2c32a83d91faa19541e58a2f145628a451686ef0be2177c5e587250ba20da47858b9107ca01f41dcc35701ea040c09d4369917622d445e883f109a20ac21a84a524a20eba131c2290582197420f8a2f0e821bbc77d8bbf079619541b4879a83ab1e3c3778b2f0e1e0adc073867904660a841dc40e7965e0adc3878349083e11f43c78a29145a1d043778399152607545df89350d4a0f1c645959e8023039c147841f08fa28bc377865d04c60b0477d8bbf079619543f28a93002208cc2cd825711020254420900c8fcb2efc32a83cb051e107c3a086ef04520da489385db28563b742cd8f310d8221fc1d388bb0e690da62c286650ce63f4c4488bcb036221e499242638cba0a3c59783490e1e0adc30b82630cf208cc8938253282e176c0d88bbf28a6545a131cb2f056e185c3a0839915263324114826281cf0a3c51786ef0cba039c1608ffb1df62a4c5df82290b0a0f2c32a83690f37449c2ed8fd486d3107c23e87410dde1994339879b11262f2c1b4870b0f51039e1d083a5051e1bbc597870f056e039c33c82330773449ca0b85db177e545c2c2959e81cf2cbc15b870f083e11f43a086ef07322a4c62d8229150e56745df88b5078e24d206fc00b002605cc69e80e701be1e349ee8df908562ca41a68861151a0e1415886ef0f822ee41e5865520423fd42cd888310fe1ffc45d8f0481bf004c1dc8baf0e8e002c0b98d3d01ce037c6fc878f069a21845498a2f145618b632e8e8688570e141a6868b07510ee6009800b02e634f406f8df9069a039c4308a930f1e0a840098521001605cc69e80df1bf2) (ReplayFast.packedGroup 6 0x297437a864f0a461d34467882b1186471c465883f10fe1d146ae83d90a0e0ed21eccab107b24f9a283ca0d169e107c90883cb0b350f76182825d072d0d2e5508609147900462a5801084d305ec0bc85010c5609a2008c011013f4b7436c8ed4802308dc1a5864f0dea1ddc3b9877507260e440088b0f149e148c14a874d1186471c04f92a30eb22a8437182d1071646dc0c983dd26ca041c07b8ddb02d609349cb401187260cfc32786f506820d141a3850714e628f429192a30e9a04f40084507852a141a2c5c13d2545141e335864f0dea149c3a691751196232446185db10fe1fb435c888f238e1a5420185270cd60e4411b864f0e8a1bd439d858b25461d64565818d055a1b8c23e864925f6107456e90c50a0e061c3f8458b827a162c6ae8aca8b1704f449a8d5d137e26ec5cb8469079654ac3d0859f173e1f640d885d3036a37140ce913686970d2c2a5c541239d0d2e1a5854b26a22c3a2a5c3050c9e1bd4293874d1196233c35c888f1056152c8f78acb06b60e2c801454b860a1ddc1c98a73052a0a2ca8e83af0bb62b2c0c9893525462e5c0a3952b2bd62e7c9b2912523c24d040868f0c896b35741dac7e510f50d2e1da86f50c9e148c3a688c3238e0d2c25a8d5d027a433225ac39307222a84a8e8a4e876b151c29186f50c9e1d341a588cf1056230c8e383b527ce11fe6ae83d982f621ea1dacd5d10f604f48cf8a3d052a1f921a5c8c3238e0646951809f827a3572009c00b0026064404f42b9835207d20eec6670bc21c2c2df419186920d340c8864f0dea07742a0834b11960ae21a5c74510fe0d2c1da87210c1228ccadc84b4876b2a54adc83d88697223c3f6864f052a19acabf828b0d2a176c2f08467103e19ec2a541dd8c9e1d1437a8aa915de149c390874d0ee2232c7918b3e83230d241a6833f0c9e11fc46588c910fe1fb435c888f10fa06442a081dd21ca193c3ba8391076a0a54335957f05161a541a585db08ce152e3f8809d06510ed61c88393146256e416191fb14910d2e54e8b15058647ea0eec6f50cce178438585bd05161ccc15983d709d607748f7834b146a182454b434b8e3e51720eec77307260e44a2e8a448323193c1a4847f1196223c35c834d067e07740c88547069506461c9839103222a64abf82c323f62c221a5d1ef0fea2b1a0eec2370c9e199c2f0870b0b7e0a2c34981d3051e064434183930509064651b8a4702e70e448f7409f8026002c04f81dd0a8e1bd40c887e302e61ffc2c7864f0a4e1d34465887f2b720d2c3048a5511d6295c476852b2ade08d416581c52ad90d2e3a28aef15e2290c330826584663bd20b9d51d0cd60a5437a81910fc63c2c32785271b4a1d348ba88cb0bb621fc40f834b0cf61c742e9893500a205cc4b68b3f03de55ca0eec5470c9e11fc465887f2b721bd4464887d0fc6233c415888f04ca1c1c99181dd076a1a04a3b43b594962924523867b0846457a0eec237051654742ed81dd2882159c1da811884cb1f8c39b873509d6176c0ee82650cf61c742e985d128ee4c8c8b5952314920aee33085b084cb4d448e58a4a83bb08dc32782950cd654741d786950326119ca20857b0a56046654c89351611027e009809f0a8e04620ebc6832579046600581910a4e002c37a864f0e9a2324402870f2a2e176c78595750fc61cdc275854b119e20ac465883f09e617d42f9811907520eac14c868f03ae07740bf82648233002c37a864f0e9a232440285db09d6152c2c58683119e20ac42788cb111e20fc1c5881f0e3a1fd42e9828103a609c418783130d8a201c08c83af057605f46e3411985321a3c1d281190a7608aa2a5c3050c9e1d1412e854b2a3a14ac40f834b167e19ec38e8c2c89271c7c33d87f50ba607b41cb41918c9e1bd445a81fb0571027e009800b013e1ddc2aa85450a8247bc38783050e760d6c24988c910fa3c2c55b838b0321124e327847f8dea0ae6293874c84d714ac13541dd86220c4c15c80491a160772135c14f28a9027e009809f0e1e002c32786f50a4e1d34464887d1e1655d4a8b87370be617d4279800b0bb611fc37a864f0e9a233c415826b0751120623480b10d2a188421d447f8716472c8e7830c876b053caf0430d946e24d453642bb85761a54310843b0162245a15dc0b9122d09ae005864f05321a3c00586f50e9a232c41f81d71192201408c853b04560e94132d0570ad6413a115c22b0ade15ac7a8422ba13615dc7ac41d7807600d421f411990e621c408c87a483230abc65b409f801608dc37a88bd0bea17cca8e866b052a1c3c32785270e9a232c46488c3119e20fc3f6888f109e201443e882b0d2a3c2c39b83af09e602e4335864f0dea245c04f86c5090211fc2498311061e011c0eb954f0c5608ac21e803522b9046608c80490625027e3e586f50e76027c13582690c4e1e9c156830d0eb204f40c8409f8dea201c39d8045013e05f43d2879506220c4c3df86c305720aec13280f10f2222441da84aa922f14ec438817f06220c4c3628049100e1e8a45ed443051521361d38f3e9083034c078481f969624d45564807806e00ec25547ff95e6182452c47f18cf61c749ab85d28fcb05ec1d747e38bc21c2c39a458b94a6296452b871f0cf6174c49a81d3244628ca2c4ca53268229622a5c8cf1056232c44782950cd61a541d784672ac5)))) (q (q (ReplayFast.packedGroup 6 0x1bd41c3864f0e9e233c41588c321ea232443e87fb11961fb443f834500021c8418687452b72000c0ea85db0566063c29582bb14a10c3602880530bb10aee0368041007a01a447d88ef0556198490a864704a9075611a82cb03de55b435e81b1038a419451c418f91e623dc5368771146e0d34158906505d20eac1d4873906da046c0cb829709e208b48f840038e42174c2e8805103de548c001852b14a2010415d88fa800729b418686610b5e16c2000c01100160e1c37a864f0e9e232c3f688c321ea233c41583450e8a04641ca83150eea1ddc464880503aa21fc293800114de23f447f852b2ade08d4adc8da914f100061c386f50c9e1d3c46588c30f96232443e888f0d72199c2f0870b0fc616f48ba869105661ccc1a7835105320e9c23383f707ae000400188730a76063c04e845c868b0a5433580df1f7e4e220d3c1a71cfe4efa149c6672bc904661a2800b0dea00441c3864f0e9e0a4c1a381190ab615142a08afd09da40fa08cc6f5070e193c3a788cb111e230c87a83470232232443e87f5076a18f4341849724ca291a1dac6f5070e193c3a788c910fa232c44788c321ea0d1c08c87f50f0a1c7c24b823310fe1d14adc83b5112a0f7409e936709250ed61da8b0882330e1c06f8119027a2252149c00b0dea0a4c0084493952e124c54e449794962914249c5e105650f6680a88c2868b1dd43bb800b0dea00441c3864f0e9e232c43f8345068e0f64adc852b118643d41b28745072e08cc1ee84232aca1464330813d26ce2a6a1eec2330e8a0f74812829d12a6254464443dd9e923c921ecc6f5070e193c3a783471196223c43f87450232291c11983b52b722c221dac8cf1056230c87a902506b62a641a6936707560ea409e8ed88233193c99b828b2afe176c08c4347919e20ac46190f5119220140eac3490e1e0adc96681d507550d1600583158dea0a4e1c3864f05231d3c46190f5238e06de29190ba813f1c3c9d140118016004404f8b5d26a22c9437a8a0b14124b8c5d285232366233c41588c3238e357423f813d21da4a8c570409f8022002c04f81b712e225cc3a286f50a56294429386570e9a232c464887f10fa0a443908293155e0d3478590e3166d0a4e3b886bd169a07bc90885df16a90a464b989710a5629442a086f515ea0d2414895171e162d542ed8493166d06de5a18293036d0a462c386f50e760d241488aaf07160674464875085230d248d988c910fa545c95485db126a2d320dbc1b722d22bd20dbc1b7169a148c37a8291155e46cc49a849711910a4e3a287730eea06dc5a68291155e1dc48128233072d0a4629186f507160d34134c7511186233c8e3882b045711fc1d541b78a461bd494588cb118621fc8e3887b242214d42ed85df166e4d045aa40e986923c2a04fc0e9013d0676387822a81d31ddc8e7801107221dbc1a48393001603a4538819d0a461bd432b874d1186233c8e3882b096906765388523120a240438783490dea004c46588c9107e21f4a8b8737041e13c427985e3017602cc32b841f087503a61c8876f0e1e0d241c9877700161bd400988c3119e471c41580e907520ebc1c58237033a4a8c0a395eb26ca478489281071ba103a6148829300161dd41c8876f06921bd400988c910fa545c2ed88c3238e232c35c887f0ee61cec32b81b70ede1c3c43e873709e613c478582370e8a03a41ad819d194608ae157862881d30a3c7a482d301d106de32b829105260a3c1c8876f0e1e1bd41a48013119221f439b84f309e2545c2ed8f0b1186471c46586b910fe1dd43b982370e8a0e2c7a480e9033b1dbc1ad8ac91aba04f493a8c5481d308dc9519025027a052c0a38d5d136a26dc5b68b950f3e48cc1e587d3173a167c44b85d1033a56ea009c6f50a4e46ca008c00b002603a400881a38a562342008c00b002600440d18af700220e5452e866b052a1dd43b980e90a8225ec4bb864f0e8a1bd4293874d22ea232c2ed87ed111e1a54233852b2ade0b2c211845b08c2438c28c8515013a42a436787f100ea46220d1c7750ee6002c00980e90a8213f4008864f0e8a1bd4293874d119621fc1ee8a5d046609a41a08ab1034640945a783cb2422176c2ee8b570ba617441408271080e37047f48feb0ade060478841a386822ac41a3834514ba002c37a864f0e9a232440288cb10fe1dd44ba89790e8a0a641d38a0d169e0f2c908859f0d1e06dc2f5822b0f421e8c3ec8871112e14ec0d1831484d3004407487750a4e1bd4327874d07ba2974467882b11921fec2a0897b12ee14acab78269051e09c41d486bd07162ac2134c5410a56122c4bb8233060a1d1437a8f2506b62ac4819838b055e4f9c0bd817f05d23b7c6d48e8901da0f4ca6b87ea81d3004437a8b450a4611f413480e922d22bdc327874d11961ae446487450e762d5c333871925f60abc55883b514ba1a0c1198a0d169e17748c0918d22e90ed644786b9051654ac2ed8935169d09a60088b450eee1dcc1da8af70c12297414a86f50c9e148c3a688cb111e0a2c2ed866b1186471c3f6847d0e8a357413491b715621dc45a7953316ae1fc40c3887a876b1dd437a864f168a148c3a688c3238e232442788cb107e21fc1ee8a5d04660ed41a08345068e2ac423e897512f21d148128b4f083e21ec90883cb086a14d42f584a508d201621dac77507ba) (q (ReplayFast.packedGroup 6 0x1e2c37a85270ea2232c46488c3119e21fc41f87fb21ea20ac0db8bad0cae0214ae08acf20ca22b453b818f16260afc2158acf115a29dc0d889cf139608cc1508255012a0ac41b685e307560ea4116843d032e081c1e4859a857b48441e5943c810b002c000878b036e195c5d686f503220e1c2938751119621fc15e8084885748442ed85df1e6d0afe34e865927c22e6c94b8ba2857b197411982a1282e10ac12940858cae1bd41c38751118643d4464884f119621fc53b822906da1b1415682bd057e0b4c32e829b010a2e6a0dbc00b0dea06441c381b688c717f49f043b58b0e4cc21bec4ed05660ed4252429b839e118c71082f284d3213c37a873b0b0a48441e592010e52129204fc387013d08ae33c839e83ab05e46f0419d873e4b720c8c191033a002c000878b0a4e1bd432b874d119e20ac0ea8b49159e0e2c115426182564702115d5c107560ea40c9828f0592570432e823725424d7412b814b14ee026c0b080a504c240220eac00b0dea00043c585270cae1d34467882b1186471c0c8822b16ca2ad41c581d48457002c293819d00160b2437a86570e9a230c8e3934f1ab907561a6822a8323002c37a80010f16149c32b874d119221f4465883f10fe06740c88bad169227344e882c10cba08dc0ea833f23f62e6c990925b03621074aab86991aa5075611b865d0e9227344e882c11e162dcc39387711736496c954841d174619cc6a941918016149c0ce800b0dea195c3a688c3238e232442788cb107e21fc16080010f1606445b289870cba07545a9820f926a1a9477d41d588fa1bd490883cb0bde083c252419d80021e2c0ea800b0a4e0a6c00580010f1656f437a8751119e20ac1d588c3238e0d6c0ce847f1625067600586f50ea22324000878b0e7609a45d68acf19460672134c00b0dea09a214dd5bd0a4e1bd41c58ae9156a2a94567865d046e1c3c20f86570e9a232c46488c310fe20fc43e91c724b63c2c39a873710f6357456c8ac30bb613ac298813d25421b4426595230b59075600580010f16149c37a81d516ca2d2457d865706921c3c3a688cb119220fc427887d2a2e1cdc202820f89e6176c32b847d1302261416986f5126a2d4c1e585f1201a3ef425580b52951075600586f500021e2c29381d50ea2233c41588c3238e232443e82c30d0e0df409e8d5d175a272c4e78b1306921c3ca8b83ab07521cdc0918197041e13c43d187f323de0a6c12e839e83ab002c16180010f16149c37a86570e9a232c461887f107e471c1be956b0e92149c09e8147029635744e881d522f619e411e865d2a6e409420e925b173517d61c3873b056e1c6c30b90fd0e9d0aee15b86f50575068e1c381a28be729dc0f88ba28bd719f42e845e38c56107c1b682b1159d171e37a873b0b7f11ec00a45af8c4e1b0c1b642bb88f60aea2cdc3ab05ce06548f8453b839e2d4a283c5232b5512d61618758892f122c73e83d316a60f2c833442b83624c845cd43b58bb60f142d6434b8a6a2cf218ac3cb0855039e2bd816f09d6039a000c00b0e9600043c741d587162b3c008c39f23dd0006005801100020e1c37a81d5062a15040db8ba4862b07541c386f50a4e1d4446190f500062e9418a8a890c122c94966813d0a560adca2a8517260611e485f4315870e0c5406f41d58a8e075218ac13d1b7d07560ea83150c120d2c483890314e20e1c2958a510a4e432446190f5092e0ed2249c1831be10ed6483890326ce28ec35e81c31dca410418d87e91b890d2e1c382290dea149c3a888c321ea0db415f82bd0d8a037c09e88ad1192213c46581d5062a21fc39087451b7e1bd41a58653010b48441e585f1094a12ac2cf84f301090d2e564877117290c561c386f5062a1d440c7876e862b1dbc0ebc38703ae0d1c30d94ea83af0e1c37a83490e1e0adc8848347102653ac43e861709221cda0eac3870dea06de29181a383aa1d42000c00b002200042a381a3062a182437a83870c9e1d3c467882b118643d446581b714e614ac2458527092e182439083050e8a4d9c1a5877114fa0f4c86a41b78fda0d120d1c6f5070e193c3a788c321ea471c46481a30a6215142a081b700062c3a0dbc3870dea1cec15b91090c4e18ac8628b6f08f6171a0d1c6f5070e193c3a788cb0fda223c46190f5119e20ac0db88c90926141c29381d703462c3a0ebc3870dea4b3425a813d08f622541da81d716dd141e3fa86f5070e193c3a788cb0fda223c46190f5119e20ac0db88c90d7221fc3a2852308fa12d452786830f0a1c1c85f82b106962c84506954b163112d63fa873b056e4bec85f8a850e0e1a0c3c244938dea0e1c327874f11961fb444788c321ea233c41581b7062a149c249895b12ba293c587852b2b020d2c9b38497827a329a249c3150eea1bd41c3864f0e9e230c87a8745259a04f46df86f5070e193c3a788c321ea4424966813d1196233c415883f10fe124c16993e706820d6c76c83a8892718ac1138acb204a2e5c90883cb0bda10f421a859f10b211a43ea83dd8f5e52d21dac2b714e614ac28b945508f229a415dc71b217d075600188c2836f193c1c38229052a4cdc33593890516099c88483ad07521a5402280ab040a25640908353080644ea0c7c387068d04662ed93e08003046439080011da9000e87a91c7070e06da000c00b002204641ca83150eea) (ReplayFast.packedGroup 6 0x1d041ba90f30a36204c30e88a8a2131bb4a2b4fc98e863f22702c1990a56108c29f867708e2381422d898f0af1413e0e9904ea20f03f45b850fd88e240fa87dc6632665230629488c0a1f30d6c1a4901aa1cb219c86e90faa1ab14e45b850bd846619e41508284a16f0d7446e88170f32120c29987670c4214226acd013202e10c46ac506b8c8e0a1a833c70f0dd626fa81fc52b207d06e60cf93d50371419655b82b5158d41661cd9016a0af04f428b505187da13a2827c3ed2619411e05d879ea07f14fc2bf49bf856e26fa81ec233050d40d681781390af940ce391867f0ba540be2be87f70afd090e121824b0c9140b610f920a9ec719cc2ea43e58bfe1c8c33983e50ba10bd633882f481cf039c0b884671ec5408611b945886fb1bbc1be501d9e4a14d49388856a02b52ec93f4fc98d0a178a77dcefb0eb532969198ca51e093c9638784ed0a6a47920a2c2c30289245e37789169db300847e44c93856e1cfc0a08ed919263c92808c53524d648fc8f24ffb8a9a108ca6e88729feb19743564feb86da46c43aa4fe98a6a22da788c6ef07963c42660cf3d0a721db46604fe18a724c5a7edc67309793f5eadd85d886d71bbc1b54fd58c9e1d327e4c06301ed3f0e2c292f725153efe1f383c28b5b16b4a9191909ec7025421d4efb8d9e145228dc2b70a2a146c298813d1df61daa7aac21d1fa6521279ec53926dd3cde3b894709e6308cca0b4f25a92a0dd2791c4ff06e93c462f4945128213c1637792969df743741ba4ee58e460fb4a2d94d709d13b7629b88b7856e1d0423e81411db21424315862521f222da76cc2b702821fe276ac5e10b793b2e38491de9d2343c48de4e898b1e181c69345eb8e4a17aa1bec47b06f939fe91a859e9cf319cc39284bc9cd719c411493b89cd343c42814e2f8ce22b7a16ac2d50b39388690088690a01375e0c08dd69c1b050429190c3102e0d743cc88cf0eaa18642834e05a1c6056c86f4df98c7e095a6e2c6590b59370615886c69b5b4e9c3a64429829a10a428e4da98bbe22c26d2d3412576516a6bcc65d04ad12f638684ed08f61db443e84bd24da0aca6a2c2b125ee501a69ec16f02ea02240aa42658cba09923c3c52d0f0d33261cd901a94830b2c5204cc191ae221265fc1d70ea132ee1d18f570e623d8a061c0c3215132de29693dc996713b47ab485b82f63cb2404c80910b532b6207845a994f191c28d4ca38e1225e264cc041007e0c02645c52d21c53226211851c990b0c4407c84e298b70fb4391867d14992b0e561959298ab3f246ae4c518db21e1261fc8cd2365293e3398a4e985b14d4785929f10f52f1623e873f1192230c90091c7055a4c3c6ae4b4d907e21fc2c286550126496a57ad18510f52bce3848adfa2c62b0e46a8aada31614dc43d429b8cc20a6a546c9e1150f48d4adc4a718bfa4d0252cc47d149529462998fb8949f17f4a8385ac9497050429b93390a052916a1583d5081e1aaa51dc22125d928c672690a50942423a4e5d18b262921c623e83490e121cf4377959d27a622d40e988712a2d1b1e39e86c6937f52ecaa448a788f6229a4dbc387031d1fc637787f0914f229c2d7c74121b616ba4dac533219d25e6338916292e3230c86089e092bb1c9490e4959829e4a824a9c3872089245e2f49411093a1cca408c387102118a6384873d0c511b1e48b86c724020d7446b944a904f468c56f88d48c530d341588385104e18a448bc6272775209e1c2834d1026209c46b9367075605ec9af49059bbe060479c49018cf245f247fd0552096128471e48f78e1223ce29b90ce91a319e4a9b48bd8e8a1a0c8be48a7916a3c2a44bc14f25f1225603a93e890e715348ed48718bb6487242cc14f216d207e82f8ddf03123a5a2d7c5af114d1ffe65987768fe717f435747f188fa148c04f47e99bc23a7c0be8f3e8f9703e43e547e5881e0f523ecd1c7092d1f2e19f912e8f231d0438782b7195a4b323bbc08511661dc638794288e731d0415b870f274a021234ec2c101ea0d5c17e462d8cf617422f1c663299a4a0a2e4c2951d21166e20883d48a7720ac1a2442b852a10aa24bc1411ab910ae33586948483010c02085b4838f16347b582c3090e09042e4814b038e493a0dbc5db26810216387931a801711f492e4001836e0214000878b001610ac5b286570dea149c3a688c321ea0e1c29584971522288c51387470c59125e3db80de88570f24042418f83ae063c3a8436b88f60daa213c47b1af106de0428001036e19e429587470cba489411982a1248e3a1a0dbc0010f1602140db8365073a14ac00583872082149c00542e78bb60aca116c14f047a12d20dbc001036e19e4042878b00161bd432e922504660a8423892470d5e176c29386570e9a232c464887f0ff621f4908842b092e08b41a687350d82109c17344978466491c3a38a0d25c62d4a215c38b25c6094c29d822c836f000423881b6879314ac15fc14f0d1506de04280010f16002c37a82bf036e432446488cf10fa20ac116834d0a563c2c1d483ab051e064c1e491270bb61ce4275857b0a7a2cf44d189a725c50f26295863f0c7a485459e814f11710afe04280010f16002c1c581b7045b2ad449f894325c506de042852b00021e2c005952f23de149c24b855b0a7a41cc2768b3c8323041424480ea810b002c0c883870002))) (q (ReplayFast.packedGroup 6 0x7fca57514181824eb46094cc7833e4eba661cff91c4a12847f64c859e963d5c2508e0e92873b741e583688eef176c2d8449589d6128424a45e5a0ce0004377830506b60d240c7870f198e403c6618943055e0e2c5b38a2b145e4b8c5d7847d2b3a17943bb880310d213ac2768b911aba21ec09e853125421b643728c849287419c5758943127e063c55a86ef060a0d6c1a4870f00024b8c6618acf046e44a65e2801290b314c477245af8b5e14b442c511b8a6a49da87cc58102ca15e261fc799187d43ceabb9213251543a611982a1282d415e20f8892a05b13ac0424f55854e3d520dcc1ff03713a262c68e8892031d244804ef58e8e3bd2791c4712ab11fce32c87f29df71be49b645e38e86178a76ec6f92421338e165956c91731e2467141ab835653f22d7c52d029e1d6436885af1171391637994729a371bb494a4d0f8de24b5a671c5410a52338c3ad8efb0d9218f4a164ce38a8218bc31a942d0dae1452506c679141932fe29382ba8c5b1c743164c938a8a1c7c3c0c77d22361e02569c52116e1120605b8480916f17842ef8ad2914f43a421e4865909e21f41be48018cbe09023fcc4070ba11fc62fe85b08e73127472246258a7a121421190e328b6159496545af8c6a1d8a28bd28b28c248ca0ebc78b03ad125621a834788ce16020c7c4950c4a0adc3878349114e1fc40c784910002075c43286ef068e145c5b885410b5d145e3778cbe892b124400087f1031e19d43fc8739285a1b5c2a091b903ae21941a486ef056e0d94182852b0a2e0e5c09e88011e1611ec24a4801870e0e144d0899f2ae22b0239cc387070a1fc40c784910002075c43283490dde2b345b8847b09da1ce42c28cc31a1e2e64aa089348ff31bbc38788b708fa1fc40c78491000219d43a286ef0e1e46e48ec86d50ff2324c68d47f986ca0c140cc83970f2319744688233244a0a8492386ad0d6240b49ef41d78a8a47120c7c6ef03ae063c3fc879103ae124400086ef19c616be29585ae8ff31e440eb86250dde12440c78bae8f23124400087f106920d94182865b0f2214a43ad870106b633223c8c1d70c4a12440008349060a1e420ebc491070a0e1c8338aeb0ff2075c5d747f98fe20d2437784910e1e0adc3a0847d0ff22efc2c2959d27a61ce445a81d309da545c9548b910bb60ad45e547f98dde24d42ed85fd1002545a2d7c70f056e1fe486d85af259a11e482b4d2384520db245bc531116d338e377849106ca0c1429e839b1722338c23d84ed0e71346e15b857d09d6021439c88b50c4e346c69190db1e451fe61a48825116a0eac042819321e51e4676e82d306b6403a312c491000211f41a486ef0e1e0adc3a085af1006209445a8311075602140c984eb02ee1e443fc836f0a3e204c2be92010a621894284506780023c86297851a8fe321943f881d78a56075a4dbc38722821d420ebc4230a7e124400083490dde0adc0eb90e30d16145409e84790dae21cc5c88f0b092b13b445a873921b612523f8c7f110ca1bbc4db849100021bbc5d7926127622dc45d0847b09da161c39c41d7870e075c82d47f18dde1c3c23e87f11927147c64947f18fe2124400088650dde1c3c15b8f2124c2151c9d89067116a436cace86271a363c8c691506786921bbc7859517171217845c14f218fe21244000886506921bbc38782b7060a2f4489485211e4222d481b8bbf22d2545a76ed0fb159d21962978864914f1bbc45348658922000428dc6630ec112464328e710dde1c3c76e88650a5e146c24889e10c522b249ee8864a0a30a841cc40e7827a039a827c72320a139c632d878d10e314bc3b04865a0ce146c377870f0922458c332861d234621944f0834910e20adc3a08ba7178611f429993d3209e2e22438c2b7092221948d1870f22c6187428d89790dde11c433286131ce243e453a853310e21c8c53550f98cba1bbc38782330542094c89387f30362176ca8b88bb116a21fcace859d173139c676e8ba08a3714ac377849110ca14c438791630c46108c738851aa0cb0a848934ab98cb61e343b04491a1f2389c87c866309221ba4a654491860a0d6c46b887d100a23543b2870f056e0d9424883492a2e0c3c2ed81d3230a18a4413959d1e1616146548ab922aa2b42248c8d710fa201438782b70692545c18785db03a612448c286291e162b14aba92a920ca2b228c2d0f920b314bc3e0449191ae0adc387834910fa0214182835b21f21d943a083650a5a41641cd8ca90922480282cc36520b143e687c9067870e419a8c0c5db056945f611a81f2a25b436c8c5912ca1f343e438786ef1db945568198398a1f3235c43e915521f203a45b850f9a2aa235c43e88050e1e0adc1a4830f21f2074c29586bd1e1626844cf822ea1f30d2443e876506ca0c141ad90f90732400c1c28f0b158143e63b2836521f21e3c40282b70e1e0d2418781d3060a0e6c85e50f9860a0e6c87c515591ae21f4402870f056e325c1a4830f03a61bbc3149517159a176c49a8b992aea4aa48aa8ba6a2d3176c49a835aa2bb197433c93c8a1f30c1487c51578cee117a8aac2b51741454e3348690a29b197412947f38ce61fca6d6c8b5116607ec8608daca27719dc8cb5135926a507ca0b512da6761422895c4230a7e1472894c5211a365672889c7010ebd43ce275857c91531bc4a8a451b856e) (q (ReplayFast.packedGroup 6 0x2f4c001838700021c0c5e486070bba418206fc47d0629000e8a588c300061c0c3378429163208bc3678bbd02e62d3c06f8b5514f9037e1c390f5177a08a406f813d045a430c5cb466f8e06000c117866f14fa381433891a323861da45d88b790c4a2e5a337c0030e0619bc5a7842926ba2c62337c703000610a458c822f0dd20e1c3378a7d12a623540fd882492a7470c8d18b7923762ec2412c22f0dd2149c3a8466f8cae48c22a6c71511e510a6364842909e31d945ab44298e06000c1178bbd0852230c00944298e2a1c0c001822f2182468c5d8842915862e5a214c62523862de21d5c715137d08b62a68c8883c30e1c06f91b129d5070637486cf1b49024e2ec85d1149a07a430840038d9e39a411780030e1223cc049870314da19bc0014093845e004c0e080030e12024c37486d1119221f40f0838f2b0d0786381822f0126000c0e088c910fa078447b867f0d9210a41d5822d16d110a637486cf0c4a516c8168b0883c3232433f87090d9214c486784bd0a8614fc5b441c180061c240e085310fde452a0e0c093000608bc38181c100264f842ed87090d9e232443e82b311e646ec7348b68838308bc00180930e0607840e0842911ae470a214c6c90cfe0eae29c84bc83c3000c384822f01261ba4367945b268213ac2ed946b0025000e049800303c20004963421f881a087c30841e18a8e000a0e0cb33031e2bfa0dcc67d28cd000e3818003163a024c11786e90692004c464887d2a2e3c2c2ed934116f9000e117800319162092001c70312a608bc3688003073a25649518b9b027a065e6ae8195a28a004a001c7030126254c000830513d227b42db822f0da209740f890b3071e2d4c1c38003032e06540dc8e6d201e30541a78fad20aa07842788d0a83730b4c36786cd0d961b24a808f7d03723eb2001c703045e254c1c78b53070e024c36883ad07560a3c19f8e6d00261c0c1178953071e2d4c1c3809327c2176c85981f10cfe00044f586cf0d922324461887d00060acc5cd8b7d09b2040c08284291fae08ec3cd81c1050e445c05f8f3892a71c0c4a991ef16a5254e0008953045d19be11783958e1219ba049c22f01261c241ca866f9c0a25e2049d1930e0608bc0498b53070e0e54114800104ba1ba4367866f176a38345cd4bb58a560e7483e466f8a3e148c8708b9a8127464c3818395176a19bc385858713de27ac117873b0dd2004c46592e31736195c20f8093178949b61d08692895b00dc01d84aca4670f9c27451938eca2ee2894c6d10d9e053c3ac86470a3943f695a8012950319d4a1643958e0643f41ca8a81177300043bfc6c924cd0e5687e877f072a2d5600088ae872b0e5433c8b54872b43f40008703176a0e541178bb90c0e17849b88b53070e41825aad0fd0e0600043bf8395217a197415081e70d5a1ac420b860c8eff0e5487e87030efe4dc45aa477fa1fa1b2434180010efd0e5687e822f0e061ba43649129072a2d5c5aa4395845e1c0c1ca8b530cae000411783870e061ba43a788c300062e6c295852720b544a61c78393163a2ed42c3870f047a08b48948b9aa297004c11750fd8e0643f48a58e05045d452e38486cf23461dac5c98531229543f638488f3045d39a629f914a9c0b2354645c1fb00252dee385864f0bc251b20eec64f03ba51843a647cb8dd21b243b6887d097e1f2c39b422f8e061c04364822f177e2d5e0009266845f1c04381822f17322eec44bc709158508be381870117761c2444b86cf0a5643f43b588d710fa1db43b289e513ce4b8c5a8818f16360e741178b7b0a7a562cab7422f8e061c045dd86d10d92109c78580f9045e0cfc19c422f8a56279c4f281eb045d225e5ab87030e022eec38486d119162c6c0c78b51112e4be48c98e0499172d5c381870117761c246458b51112e4be49ae8e05973204f453f847d12f214dc7344c8b9c0a1c045ab870317761c243678c8b14b22e6487e90790ab614f483984ed16f543f629892a69c0b2d5c381870117761c2483e8c8b8a562b0c5cc4b5b8a6e41fa5acce0521f92d5e28f87030e021b3c29090e11731245e46c88d710fe21f448b4b55963a063c5a94b4b890605042844b418eca000259ac5e10bba2eea2fcd48d0bf10df65ab923316b20df432d878d24da2d6c384876124da2d6c9198b590a522b0c5a0437d86fa49b45ad8b550cd2322c8bc88d911ae21fc43e8b3516962d5c48bc709122d2cd6919905916b10df69368b5b19162d545ab8ecb11ae21f442788d910fe1c249198b590a5e49c45a095b91696197c37f837d21c62cd2938d26d16b62d543348c8b24df21ec3cc88db0ed149b69198b5924cb1e2479051e190f650d477d4c8ba4662d648f08c8b000147868f08b5b191714e429b8b3519162d028f0c8b923c22d0292ec68108b548ce00988c3238e48cc5a0887b0a6e14d45ad8b3524b3000493052578cd2475a929c45b24a3102c1f7524584760a12919c01311864304211853f0a56438c28a8b350dae470c5ad800110e5486e211854d0a2947d632e91f4a2e745cc215521181c2481e0458154a3e3150ca7651e5882e54628f0c53524c22cd28e7cdf502fa3af28e2c34d0de21cd21bec4ed22120df45a551b78a6649da8cfc23b1de9465e09b807d0816105422e51918cd21da28c6d0c112f146161f0845ca2d311842109544a2ab) (ReplayFast.packedGroup 6 0x235c43e81510e121b247ed8d0a90b326d43f7c68716aa1f2c0a8870900061c04364876b11b2235c43f8f051dba176c42c45cd8cba08dc33888d910fe1fbc5aa81510e7a000c38086cb0d9226d47828edd169a2e842ed841d0ce648742e685d08fdf2d543e5815100061c0448b87ef0a422f123f7c1510e121dac644851f16aa054400187010d9e1b2446c88d710fe1fbc78285211dba2e842ed86731fb62a042e84c8b82a21c24ac94c8996aa1f2c380851f0d9e14848708b4698ab06dc5d04bc596be283c50992e3174d245e48b8eca87cf0f9c22d4b5582a21c2400186530dd22a4629393168ff314ac3f7c14f194e12d23e5c1510e12000c54887ef1522054424883650eca000c38187010d922d54431887d0f960e6c8728b110ff22c1c27682b3143a177c3b78fdb16451fe629e907f07963b74782878f20d2176c59186730ff1219e9e1937e8f9705445aa876506ca1f2c1ce886710c6000c9f085db1db9219e433815116aa000c4318f04976f150c26f4bb58d9e1b24a0c486782a21c043678a910e121dac46a90db10ce2f123e5c70102a22a445aa8709176a315464587cb176e32245c14c8b82a21c243808bb710322e825dbc87d1112054400186d10d9236a45db92a898ab05443848bb516aa21f462a87cb02a21b3c380870915222d5443e8819191604f48958d0b96e2150c0e04c8ba1de29ac53a8c898a7a410a62ac1510e121ba43689586976b05445488b5510fa19b40a887090e021ba436886cf21ca2ed4ac38bc59cd22e825dac6711cd229d25aac8d726bd2b4e2118f229523054424883650e121d9400187030e021ba41c38a910f1e556c9af876f11b2235c43f887d15a61cdc39983a30bb657649f0839d20fe3d0c2ae907695a713b45c48ad30e623b72569c70925521cd40db8bc28f971f2c0a84a918d9e39a40a88a9126be23643f6887f0cba0e1c38480030e021b2452692cf1e0a3b7453a8ba10bb619c4114847124512a461c38a908f9713b423d87ca952305449af88d910fe235c38480030e021b3c3648ac31e0a3b742ed8e690cee2e842e884bd15030fb45694a4d8796195432e86cd0d9623441508233083a4f7c12b81b1012a50cc77d47ef8fde48ba50ec7091d964e048844a0b870e0df242cc37d16be19cc25e8fa084cb4d7c0a8c00304ca054442c88d503f62826292928a9147468c1be485982a2228c29b885893d3413c1f692cb261204148d5485984ca228c0a887690c420a4629190c50f324d2a0a8c58b11460a445a282651c0a0544238867704ca1b3c4f48a73047a4d7425a8b0f2346470c4428b9f10b22dba4f6d341173d27a64de86cf0d9225e433891af234645e43898b0f173e14c45b792cb28b6413c1f68425084213e4082938f0bb126d629f912891470a444518a23144e2d944da92e3175926d614888a316ca000c13281510a46197411b92a3027a107c62a42919146000c13286530dd20e1c2c589b505222eb24dac265070e000c32986e9246226d48728a72937f45e43b58623274126d61328003070e194c3749549136a439458749b584ca000c1c386530dd242144da93e10bb608b24dad0e5173d254e3c58a809147228c0a842658e0205441328bd311471b243c592668eff1c6c7f445f98f164762132c1510e021ba40018687143228743bf8265175614dc2fc42658e0209945b18a1b143e4b8a132c7010d9e000c2c2877f04ca2a3c3388655114639a45d5482588fa0f2c29084aa8fcf0344089937a84cb1c0413285370a722eac64b8b8c84cb1c04001877f02a2287450c86870dd21b3436585f904ca2eaa2fcc41f0a4211f432a83cb0e7a16148f0887b001621ac434887f107e224c4278edd087a10d433684ab0416100c05a811f0bf11dfe0a887010fce2a3c150865d0efe2eac30d82270006094c12b81b1012a0da61e583691df51f9e380822916c64a8c09e877f175611f431585370a121e6446d93348eff1c043bf8b630da2089c3f3477f8e0205441138229151e1b3432e8ef488531f5c40643458d9e1b24ad384de82a31dfc293858b068a0544214853916de2e9433480030efe194c374928f23522c3c0498b9e8eff0d14380858b175510a60a884290cd20d14380858b1756004c337c8c3218245e22c5c6cf1cd110a61a281510eca000c38187010d922e9421488cb118621fc86091cd17820f2c76e85db0a7e19f42e884070f1e4242214c345174a282c5048701179a000c91792e3070e2d721a2c1510e020d145e6866908522e3428ec7130a662bd2214c0030e020d145e681510eca1e3c2a1842908fa000c38186e90d9e1b241e58521250213aca2d84df0c0e101c84944298bb617749a08bc6868b054400185232516232c461887f21820d143b4866d0cd22f040db8edc868b054418a80030a464a2c46190c123222e1a18ac7131369024e8dd867d0e061b3c364854328b60fb427b930901250aee3349178845f45cc8d941738a6a49aa0a8c0010efe1c045e9817316ca05445d681538b16065a0a8c0030e022f4c0b98b65179e289c51186cf0d92004c465887f1dba176c2ee8bc9084619f42e885d307d214fc28e815302a207b40f78010845b149c76e92130ea905ce3808bd3179e000c1c3922f1196230c467887f0fda43d44158345152205cc2938edd0bb64f849a08b2d05762e3a0b9cbcf0e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8e1d290448c47036498044d380a6134a2e3c6630ec507e60fc9109174a14dc3119109174a235455681f9979e171c5ae81f91aee2a220fcd143170e2f3c2e38b5d26a22c949819109174a120c39f8e750f222f042c38c9303f22b8273acbcf0b8e2d749a88b2503b21e445e041f983b216dc1618003170e03f4182825d22122e9429a8547216e561473a910d03f20bea8a1d259179d324e15786fd179b0d049e945c7979e171c59287cd8e4213c22e3cbcf0a8e2f3c3e68bcd070e00048848ba502824b3440982b7060a0d949638c930b8e2f023e6c2b7060a44245d2814106ca1e249638c9326222e1c241853501fa44b420f87cd100614240c5831110de0e8c1ae92cc8b8f171c5c34f4b8ce23d2a895c35b203544a6331823726fa1d8a884c52b0a7e4422522ca4511b144268848b57179e44a48959291179944ae884851aa25314e489451098d1604f45ab814f16ba4424894d0e3170d44265e785390e261dac46a90db0f1e4d9c9ee8ae096af108c2a087650a2a1b5c5ab50ef8a8255ca85bcea10b82043408793771dde01c40138f41014a1d9e0bc8de28c4745e4442876b234619c4592871317822a248dd8b8686eb14cc24190b7225a0dd446a86230ecd41262ee90489163468c8bf88b0a18b10241f750b588f61b1e38986c68a231b5c288877ca05b07bc9f6502788fa4afa407c0c1055510fe4078372886f10fc30c84369faf163c2c6860c9f43004c9098efa9e97450c7a586bb276d3d2e8b186b722853a16327874e9b97195437985250ea936a610b93989b4b000c18082fd043a4bb2609ce9702fa377a5dacdcb02fa3a125a6c4830a661c4c85a4a4590fe3bea044c089006526963a39026917752ec80a953d0e9d221e0018041007e0bfa43bc00300da010401f806b2b29219e2ec821f0ba520a641483ac8ff3196443247cb831e0df23c8c00127611c0e0c78a54847b08f45834701964e063c5af423d831e2cea0efc19f03bd0706024915480071f2c00141518a6a49ea06bc33f2551024e32e932a80071c0438181c102a2024c2768b9109d6000c11e8bd101ae1b3c364854328b6137c5e583d70e16199c2de888710ee56e2049c1c10e061c04001823d17a20544049870f1e21024e0e087030e02000c11e8bd102a22cbc0498b910e1a3c42049c701047a07043818bd102a2000c0498bcb0e163c420d0c1a10369077e43381de8e07000c06b858a847b035c001858b01ae070400187010da23b7443c91c7047a1c0c5d78d5d092e04f43ac8b668e071b3c3fc87010382054406b80031dba21fc45d82b317221c0c33b87908e071c0c203859b17691e460a8800301ae07043808edd10fe22ec1598b91150e054400180d703821c0476e887f11760acc5c8853d00020f2c848852b0f2215fc7a584450302379a3c8c6cd0d9606648368791073908f638081c102a2000c06b8edd10fe22ec1598b910c8e08f45438bae847b18dc31f87030e02070400180d70002291476e8879238e0f2c36686cb1aba21ec24b818716ce489c6f3823d182523d638594688be339b41ce458b969a3b72134c8c90025035e00186e902a2070447a858b04d20b4c29285f10bde176c23e80131c1a2324427880701ae4d044d242698be2177c2f782d3140a280406bc3cb08fa14843298013032e232c464887f107e213c1348fbd201a209425280d7016a047c92a458b800605442ef81c11b4a162c5d14da58b1623d42ed81c102a2000c9a08e0d16e52ee638692b8949b2d9c0c78b2e91eb1c040018151038217a45e885db0bbe2f2c3398a4d11e92a1e2959214949b000c0e0870102a217a42388bd091eb197400086aa8f9707045dc42658a8a00043be41c18b160702116c7cb2345070613285370382099429881510e12000c38086e90d9e1b2411689c5139214e45b88da5150e2e82116cfa10ce219b40a886e900062f141168a4d14dd08b60e0800304ca14e47d086650ce214c4364830d11ea4d7411648f594c623d46d2422d8ca61ba48dd93e11662176c1164a818e1226d67029162838305445408709136a40b44bc88d503f6235c43e82650a7214dc29887010382004c5b84a81936a40b4132853702a20e5454049b582a2099429c85370a62000c38086e91fae2c445b889b51b522e82816c2650a7214dc298815100061ba436786c9148e298c0dc8da914dd3f5e7d0866d0cd2293613285390a6e14c40018527149a2e744da8b6c845b0e1c1164fa182a2000c384916311aa07ec293928a9e4719e41508471224d383627688469b53177c6444da58d9e024c23889e89503099429881510e12000c38086e90d9e1b245d0853912f2177c5408b709a172d1c2488b10994f0e1c8424c8b870e49fa423c3cb002649f44234c89a95a545a5e2c9712ab648ba5aad5b9169b484c0094a81950222aa543c5df1156468c540c3d711ae137c43e92ae936b1a1438186cf0d920c34a2d83ed268246ec27b84f90bb20d1410c80192a0a184490580a308b9245e33b845a90b3223c93647ef8fde15c42b98f608fdf427c2ba8f508f9748d478245cdaac24a32132c26524e6322a132cb550f96054400187010b9a09945438bc48b9b2d540a880030e021ba436886c90fde099446c88d710b21ae443e89171742177c9548da92a2e0cfc0e98b11066a17341c78a74922f1c045aa826510b2) (ReplayFast.packedGroup 6 0x2ec05780b5017232346018be718c2067c0438c7904e60292002cc1f19d61f5c00280bb015e1f1c6468c0318f2335e10a8273231d001660f8ceb101606d4657811d006e18e431887a5009601240228ce918f2300c002807b081610348c78ced19e609cc3988c8d0d5e1a3c0fc4005806e307c675880b036a32bc08e87a5009633a400480050fae1ec4076922919da127c6779401012e31c45f387dd02ce314a405c3f108020fd44058cec983f06d465785ef18c24aec60f8c4901a606d4657811d199a03c43df87d701da1f74638858f0b26335c452937f18f133360da8caf18af0b7c6664c1f836a03b437186cd18ae411c17f8c1ea08f315c0da80ed0c8618c43ee825698af315c0ac8c6098af06d49698cae8fa31954a1841b599ea06d42b8856b19da127c67745ef8aee33d2214c27721510ffe05994b4836b17bc64683ff18f200dc02481b50fa61f1c1008c5718c2046c67584290fa2472262bc1b50fa60ffc63c87c70f5a315c5f3816719de127c95f4c57812a52d4624927902b633ba2f7c1b50fa60ffc63c87c70f5a17bc6018c5717ce32c603f809698af092462b45ef87fe31e40da87d30f8e17bc02681b50f5a0104658824905a62f9c9e694b5022631246368c3298af06d43e983ff0bde31e251dd27919dd1f1e67580bb016a32345f382490bdf3334a5f8c7088530fc43e341b5836a0ffe945831b19ad06d663c83ff1866044c2f780370092315c3cf8429036a2f9c05980b1191a28ec63041b5807a31e41ff8c33022617bc01b804918ae1e7c07686e10dc6335c0da8c8d016e02b46308c03009a021c0ac94b098af30cc1f887c722fe4bec67947c78b1a163c62b43ff87fe1f1c64643ff885204ac3218639051e411c143810d22aa31e41008049006e16342c7919118c2046c1ff5191825610a43218639051e411c143810d22aa31e41008049006e1b542a1919119da492408f844b0f3e100467551918a8618e432085732321455636a80bb016e33ac630844d089615cc9245047a08e029c05980ad17ce4e1c601504798f2080466b842918f2012401b858d0b1e411c1ffc79f07e20ffa823c643023e33b4a6b8397096a0d6a62bd4fb1a051f462c6858f0d0e1a3c3038cf28f8f04acae7842988520c7466b45ef8402081464692b919e50ffe1ff94fb19e510a61828c7900921f1c01b86d50dc630cc19e811301a203fc0da8c8d040217bc67887d10852300c0be8c608fa310a463080b70f3e1134675845522a917be257858f0b2212dc25d8ced24a233a2214c55d0ac233b46758401208d06d631c86410dc618c40da8c03009a030413b80a52152005c624818519e2151c62b41b582fa06246308cf10ac633d20cfc5ef04ba067c18292db19ae00640108d53072d067e97b87d118e2067c10192d706a610a40da47d18bde09741018049043609249da8be705a60d4c4068cf5006a032415586a50d5233ac68180b50f4917be67a85ef02420494630857519d917be3e885ef251e080c024929d04922f9c01a879f0f2a1eb43ed81db001b003404b529d809231c4a59819f253917be2f783050612188c619528f8b1a163c1f88cf5257a4a3c6198cf31a064bee1fc8ce9088e112c6788189180545561fa8ce88bdf0cfc3ee85ef061230cc6108c7105c20474a5380490fa233d48aa928f8b1a163c1f883ff257a33ca1ffc3f107fe0fe4405d22919d11f7637186cd05fa4ed22f7cc21023a529c10181d3009231c40cf82e103b61f743ed87d310164a3c1a987d125721e542f78cf2a4ab034492a52d785a64ed496b8c70a5ef4ae46798731257f33b42ba8cf4a57316342c794bd19e91f4610192bf18e2067c96987d118c21f6c95c81db18660d0496d80d901c2308462494e50f7e1f5c9bf52db860a0c249788c328fa31f4495f8c7126fe4b5e16e8ccca5a70e8c66652cd84ee4e1a95fd2bf191a0e8466652bf849233345f383a3016a318467a857719d54af611186a50c154aee1d38c8ca573080c18481da97fb02ac05b8bfca567177c2ee81f8a55f0134028828ca54f163c2c9821503ed4a7e2f28ae8a52f00fc2c985910116036c01952958b1e164c10c81f687ff0ffc2028ceca51f31c4a698c78a517163c2c99480a507106493e517f844a45fa93ec2231fad49e65f3843119d549d61a68860a4e30e145b3526d87160e1c55a526b8c8618c412c4c2ba92230aa91ac21903e948c610a918ea37f010410d91bea453163c2c884d107dd354e31c86410dc618c46a951a7a34e48ba90ac6d50dc6163c2c98337114a4ef2909d5b7177d331606c808722f5320e63a8cc505c230aa62bcd530739314e6418c5918ae0e846295193998a0e8c6344c6d81c231b28c8c4d108b5463633e83ed27d93dee16f82e11ef545fe20b8fd6a2df10548b751798c5e4b6a8b9c41300ad452e8c688b2a28b0e1c3ab51438cae1bac2f0945f2365442636486cf174942de2928e759be63aec0be8f5c96f71bac5bd4d778bb63712649c5dd06f919ee33d871d06192f3e031806709f5110e33b863508861aaa4b8c40b299121664b886eb0c9e19a438489e12752216446c49718c9e25c4a754829852a20a42154bc18e2a488a5d2c04f00a613a25c3c3c90a562e1c5b090e30a722cda5c3c68116bb2d04592cffb15c314447344aad8a561a2a137c26f01192a2625984b91d79)) (q (ReplayFast.packedGroup 6 0x25322f1c95f031e25f22d9c96d0dfe25f225dc4bb00021e722d1c95f12720d0c50d44bba6ba258c51184bb0bc914564b18a23031e260a25dca2312c621dc0c782c31305090637c9280834743f415940d78e4e000c16089a4803b035c2118a8701ae5414a81883100fa04240d1852b0a6218244d184230e8e010402185190a2a1b3c37286d7003a11c450a86510b46462450182410b6627ac1e585dd210612ec75542418c16198412045a3827a010430493e126b239b4aa0838f130600042be9111118224fc51586fd24c50076342801d08b60fbc9f08e6d2a8200042bc41a38a72108c34285311cd214ac37085190466178c891899f0c96198429386f5131a46a42c581191329035e418807d2a06541441b80d7100214dc298860914561bd429185a30706068c4c145a38b460552443c64f23512006418807d0dfe5414a81935d02aa20dc06b80430a62182429b898313d605041e58ee88dff1bfc40040d78a6218244e6853913122f5430489cd237626bc3368711008627144de86eb0b4625a44d491a31242235c160888725d2035a4d4c2b10712405241bc83100fa14c4304838f106e2dd44b489cd0a7226248dd89af0e2219b44d489c5070e458c46a81fb219226f24d4c7270e8626f431491a31242235c1609329110e035e43e80d713512dd6418807d0a6e2dd25eac2330cc652da5bac5310c120e3c4c189870d1224fa4c3c0030582326241bc38f106201f429886090d9e1b9441b898713061a2464c893e930f20c403e8537106f1b3c1c78041008614c43048969139a14e44c491bb135e20dc97389a8906f1c4437c8837067e4e0c4de48378dca11e44438921070a3702418c5310c12013c0268053216620c422e90f7084618d414689d1071e261c29a8141134e1c9c274910908e24b24a3e8a17144e3f3c4f7428d80a20134323863d051920c602990b3009a013c298868521ee108c88c92470c6a0a3c418872709d24b24298910900a6013422e853708e251f44dc89c1281226aa418c5390a6e262a3f0c273042a203a353c72124cd029e32a947481131c2437a8dad0e69001e05880ab000e52ac5ea808917ae11340bf8bee811302c40038be12956105c5f880ab17aa335c5ef844b17d216ec053804d18da0222053c0050b1a163c02089d50b322f72044c0b1000e2f6400380b101562f54a55844d02f62fba003c0b9000e2f8460380a7259a3362003c089000e18e432084650ab200f40448be1049202ac5fc80070d4e013c6028005082e30440538c0908da1f845fd821500fa049c2508bf48fc300142cc94f510621f4ca6982d3094244f45fa46a78156301423680ab17ee00145f0841718221664053858d0b1e1a9c604949909722dd44c885bb17f64a9c10a84a1242a01f40988bf48d4f02ac5fb80050b322f8402a80a70b1a163c3538bfb29ea16ec41b89d70fc245b49e08bfe8d4f0144953916d2429001e05580890daa1b840038409088e1a9c607856509c5303e05580890812111c353922918120014250816917e91a9e0028c0b0d4e48a424e8c088d4f303c0bf8bf68113112c5f086a702c20014026932d0dc211340448cd7082e163412480ab0daa163c2748c2f188230ec60b8c291832306c61185990b7612ec5ba4c41987205fc6894c3b89460012617cc3d02fe30ea353cbe1010e113435380a702f631145fec27701491a9e5f080a717f9105e20b86a697fb029413b8cde97c302dc5fe8be10172323c617817f089a3272617cc2f01121134620817b193930ee608844d1a4130de1fc87a4885303042144c35844a47a2619c58d0b1e17a42f089d697c302dc0588be098434c741cd47c78f8e33e260fcb410f1d301e05c8c0697cf190431c845e800b2f9c0024c039a1a533c67e4adb8b1e530c60192b30bd22b6a601c58f293a530a5f3c58d0b220f4a51dc6390b1a18c42c7860724fa1ac2353c58d0b1e1a9a405c3f7227d1a9e353925e8fbb0c8494547c79a0e12e461c47b988f612aa2f7c6530de64212259cc3b0bde12cc25b8c348bdf33dc25d8c36836b04a49a94089809e0384044400f881648a2002c5ef18c20014624800f02f605e4678844d1805001600785ef18c20014610819f18060604678855f19e9003e0078cef000a30840da8c4902ba49e20dac5ef18c21ee40028c21007e06d23dcc00f147517be0078cef000a30840b185ef24f106d60da81791866300c0278cc4801f0014610816518c2057c624817b001e33c2272c6d50dc2013c02984e4836b0014610817702fa3124601819f809a4a5a003c58f0b224312002c0070009003e2aa8cf4800f06d465780ed041a082464687dd18e1001660f8ceb036a32bc08e80051866034466680f10f7e001c3eb80bb0f8e323463c9215254d001e068804719d606d4657811d006e163c2c887b90f7e1f143d283f11a060fd467483ef095e03fc1828309252a31e2002cc1f19d606d4657811d006e202c00287bf033e001c60180450f3e1f4c0078c7105c25302044c5930b2200f4044400f983e33ac0cf880b036a001c60180ed0dc61b3417e81b501da1f746468045195e047401b858d0606524c63c948919e5001e00287bf009e06d4657811d000e31c40208c6d1892034c62b80f0800f00143df8c1f19d6067c40581b5195e047401b82e101e2001c00791ea833f06d4657811d014e) (q (ReplayFast.packedGroup 6 0x1fc42ed810b0eee46d23f8c5b104ce28ac1c58a23069a1bdc43089eb0fe22052430c5b104ce28ac1c5834d003a243c3bbd22f1186197487a88ad13061ddc14791a6902b099c2d88a23145600fc0218a030e161cd400088b5204638dc0fd84a30ea11dde01e804124591bfe1c894770592017419b410b8082010c08546258082010c3bb810b00da01ac1b186250dfe1ddc40a89f9003600740fa890913be194c446895b10c24cdc4bb48618e420e4490c4815803a24241c58675003601b42c787f10e3a48742e889df03e648bc46190f5115a25dc32e911f089e51da3bbc06d00d60d8c31286ff0bb620543bb89de902b0074484806b0032006c020804300da19643f885b503ea27e436486d120c6256c19c81d702111dde00e86ff12120e2c32e922f118643d44568fa912ed1bfe1a6878b03ae00fc71b8043204601ac03784fb094240c2312c5b114360d3400e890b0cba23044be878b0c4a3e9c14788608c4b16c450d801d121623044be88ad10261e2c2ed862524c2267a312c87d0de20d3476745b3869a40ea2d8d06704cf3d24133801d00d201b41554365800643aa133c6250ce216c43bb865b0c160d947a494b7051e089c11b89770b66246437f87090bb6177c1a6897906fa236446b87ed10fa099c0e982b51e1625921b2c5b10c4a1ddc3c68f49051e189433885b10eee182c40a89330e1225e446c87ed22b6074c248891300d647041b2865b0eca00743ae86c90da247fa40ac28f0c4a182c33882b110c20e144568515069a39ac40a87130e221fb44cd89f922b6074c8c6477794363d2432e828f296e182c11b893924ea25f237fc6250b6225dc2d989190e121bb41a6914b0e69189630585b1003a242c47186251206196c37f801d296e08dc1c288ea8dff007431289030b62242c37f88fb00861e341e5904a8c4b0074034806d0d0e1dda2d8c6f50b62193c0098527118646a486089e1057645944fc8713133614dc31289bc91df0e1c43b48e78e121cda43bc2291e951fc632c87f08b6321dc2d8801d11de239c1ca895a91df261c47780131196230c43f90c112f2468c38489f90e26266c9a08a710bb63b744ef48ef803a2424471834d07161c2437a801d0cae004c464887d0e6a3c2c2ed88ef2682421447e48c18cba3ea243bc01d1206004c46190c112f21ffe38481f88b6300742d8806900da1dde1558f488b6301b400e801b060a07cc38a86f50082010c3bb89090ffe0d242938657011246a46d685db11fa3c2c2d882b510ee26323f8c04100861fc243bc01d1c1a162c8c088ee8fff007432c88fb1c1a162c47785db0bbe0ad447e47779c0a46ba35ac38b24fd178e1578920832b065443d45a38cd21a4a135d3411239042e32c85b0803b042c135801d0e961d94035804300da01bc912878f0b46178c33088c10c220f2c2c585df13e64f841b089550692408a2f1c233296d168e11994b7244a042c135801d0dd601b403786610c222f14085826b003a004c42c88c30bc243044ea952927c2254224dc6690c9e1ad200ec26b002648940fc810b00d601a4036806f11864304a94895b003a0aea1afc7092aa109ae5ea806b00d200fc021806d00de286c135801d06be13b44cf85430936271429585a3093a127c72145a3807e010c72584a12119126e50d806d00d601a4037826b003a042c43d879911b63b2c9128a0e86bf01b4035806900de09ac00e8a1b0dde042c3848041008648945078ecb143a235c4f2887d0cc21ddc399426b94361bbc08587090e7a01ac01f803d008601b44af85e310ee24e41af85a304d6356c6978be30936128479b426b9436178c43b85a300da01ac1af803f008601bc3ff87eb09f6251480f852104d627124a2c03f00861fac219842f205215c481b47ff9436178c43b85a300da01ac1af893912be2514085873d129a258c217803f0ffe38b42b58e368fff1bbc24d84a10ffd258e01f80431c560b8c802494d8086159c2b29023085e40aa4a2ca1b00d600fc020804300da25142f1887706be168c4a68e111ee21284251842f1eea3ddc2b28f72928b01ac034806d00de00744b1806d00d601a4037801d0082010c4b48945007e01044b684331c3212847c9496d807e01040218f831c2925a6036806b00d201bc00e8041008625a47c385551f1125a64b4803f008210bc4b685531f1a128470b496d807e01047ca84a11c3525a602080430aa215947c3842f1f21258e01f803d0082010c6968d491a9e12842518d4b0aa235324a6c06b007a0104036835f0b46351a4a4c41f0a4a4a3244fc047113d21de161887687070e0c16491bb03e21c9485c4945928a3e147cb842f0ab23e3a4a2c041008610cc2188f870ab23e02490c5852405230691289d8906f193c3ab4831830e060c73748019b6206146c1460b930e55aa28ac51512660d044ad451586920d3448944bb9d864dd4733410b800212ec08585151306261c49f8385127e288c035806d06c60d348074609869a1faa085c4bb021600043418019002e2b840aa410b89760004457810b12ee256c943899b0c12286c1c38cbe8c131bfc45c89df137a1be43bf410b915e01ac037928709f6042c0c78608821701ac00c810b007e010c4a289650e1e13b407e8dff1d4e128c75a852f0a56178c80889688c1300fc0218945129213b477b908b1c92128c518852b0282) (ReplayFast.packedGroup 6 0x188430e8e208a0714dc2814807858201a23fec21b00d11b16362836e8f732e3454791bb1655167e2c282e305b2575c2cf47b7880e53a42cd84de8a7703b419f82fc85730e1c29d421384260ae20f4c1e90c02257200bd341231a08640f783ed0e4a19f4186896909be413c082812d1226005c2324757a54608dc16182f30cc2073c694453b8c9e1d5c46588c3119e1fb487a853a8ea71cfc82b452d9f363e2c2dd8f6686d30e1c8b188d521b607ec3a886bb0ea500661b482e50a5a00644dd852b14421a04870868b0002144200cc01906d114b63db89bb003300641c3838b12ea054c49840198cae149400c852c8f6f19b438888e10a5625144ba838722c6235486d81fb0f6e231a1b4ca190a9226ec01a803906d241644ee4787806a00ec290841f0ca2229c21b45498cc636ca175d06b249909a637a82eb109e09a2296c0350076107c292843c85d700ec01b85270f710b962a489ad05d627f429682e527ba249a172c2e51402237c2a489ad05d627f42d7837d0c5227da172c787124e2624172478785d627f42a48cb713590b9617589fd0a9226b429687c113a6237c2d7837d007200dc158838505ca1ff443f88070c9a1e1c4f84989869a27da403c03900761bec2cf454985d627f42a4905913a5152601a803906d110de23e880685d700d401d89950cae0bac4c489ac803320fc00c42eb8846195c4ca898d13e219dc01a8039007600dc37a85270eaa232c464887f107e213c3fd859f086e12ac3dc89d308ce1b144c982eb0a92249c22d952325d126564ca89ad13371bd4291847d100e214441f80350076195c8064995931a27c401d800522a2282a4c6c0131192213c4c689ad007600dc37a8527095611e4734498d8c9e00d401d8525083e10f441f88cb00252626292841f0eae45dc21e49878166080490683fe930752fc17187d712fb1efc2604017802e45ba4bbc0171aa525b600b90ee89a7005c2694969802e27a24b2c017232d16be00b85ae92c7005c89d4145802e05124afc0171481071e00b81c692b7005cab94955802e56ea4a8c0171d0d253600b956e928b005c9714943802e482a49fc0171f3d234e00b88d29273005c8b64933802e3f42496c017230d142e00b850a9253005c9d94925802e4e2a48ec017249d246600b91fc9143005c4504913802e46aa487c01722f5242e00b911c9213005c88b4033802e00ca03ec01700f9240e00b865d281523f62178d38845719d411548fb915218b44594809802e1b7c16882cf046e44ea189c809062523ae3378e84845f195c11744818ca21202405c73f204d1dc6025880a86eb1c4c1ba41c180720702132c76504c91bce37987708e57193439548e38dde3c1a0efc1ff03bd1e463b28790904b1be441248c18caa250a1b4c65506d11f2629a92d483bb1bac0ee46ed8caa1f221afc6ed06bd22ee00191108983044c26040d381a6531245ac2c300d1010e10c8042871f03045fe4383871e0e0a166c4871f7d064616681908d3b000c34e488d80064b92430c0031ed52136001940c9053000ca11430180060c0217ec00305f91c160018704902b000c9e746cb8d961b3436786c905dd1fc60018e448eef000c68d42bd8dda0af23b8c73b1f85083e32c820e8e57199c8f346ff895e4f8a0dcc72303711ab6001910e8cbf1964527462d8de21dc204fc6eb013d0f1e39f83c68c4b1bb46af460b909a3f8a2e7c6ed2ab516c638493a88a2b0f2c00244c181a203c201ec0db024e0424311815f00790c8619092aa894f3d0c83f81811bc90db60fd90db0562501c30d836c891b1c4c45d433d867a0cd4072958888bf3aec0c18df286631c8c18642ff8c5e18d422f42fb9a863d3c2178f46858f197c9ed426b9a6a10c4752426790f650d476e41f588b2114c32441e180060bfa083c12b29b24f2c083810d09b64ffa085c01723c901be01a80a90f2901b6099950e80d71c243888b9e80d3000c17d40438662173a020c003058e0c0201fc15b0252038408381b528f6022c01ed35d21c6055200ec6f50a464a4c283401b8bfe1aaa00cc8cb0ead005e30582670032005c50a85b11456193c00e890f00360a541c593e51196230c467888f238e20ac2158467075a064c000847f207e273200bc017051e3d2200bc0190b6201bc507801d121601a403682ab003601ac01f803d002e010402180a50a8e0d8c50d834d0ca23f1c7b48e1d1f8235446dd82e3085e0604414406f80360074034806d00320aac133806b06c601bc0fc834d00023f2a037c01b071600749f288cf105601bc253890880df006c9f288c321ea22b4a8e801b069a14549a889768037099c49f854700de006c8ed406f84ce000200dc019125a00744718267127e006c036806f0e3a1c840fa89291266183c7dd8912803318944998625118224642d88939070e042ca7586250032232443e8267127e0acc0eb891c821716c431286571271006631289330b62189449c85db021624943298267127e19d400e88e300d6006c03685df06c624a438e848d0c5a07cc1eb8777245e1ab446488c30e561cc43b690f5003224640f08d230d8a1304135401980d6006437f47778c4a16c449c8267127e0e1c9a889188d5b1894085892504ce24fc33a85b11272469c147865d0f161ab2312c5b104ce0074035806900da01bc1b18625121e28ac511834d0716)))) (q (q (ReplayFast.packedGroup 6 0x12c0228de894334b24a9184e8941f104402b49c58c8218e423049a5a126286c7f649959b2a16723afc75f213635c4217908c8f0715d40b64425a2ca45c42d142fb884a0bea3afc75f1ad210b46b6475f886210cc843442598ae27121bbc377017202dc7f843779e3202ec7a8429f853e0a7403e427f86ee0e6a126ce3b1c620b7470c408f8d0e2d042a392c7011e04cca7687830d0201d460487f709f62f8c2088971084a029413b824d02be15a44d2424da05e058c4ef40eb81d63b2473981851ec103ae630817702f63af2063d3e5256a431a047cb410a8e323c063827f1682151c96386870f06159404740c798e209fc06380eb1682151c3a291db0f061a0436a857f049a265481a8bd519190bde0c0817f1b2109fe0758c7104fe15945a08547258e1a1c0b08c09134909fe2a38b4123b61c8436a86d90d020bdc63880eb0e8a09fc222832d0602312213fc547168203ac13f8a1885ef2d042a380eb0afd09fe17b8c8c81d72d042a3813701d6476c35386d914420d6a075c5731682151c34380eb258e023c3c140eb826e263c63885471682476c36c82fd0dae056407581670d921d7c2b992c717c61e0c649828104fe1a0492391e30d0e116c60489130b4e283c656868f176532b68308c9d874240ea5d9cbb320a53266854816c99271a042b98be3017e0294015842524a532367398f61031236d2638cc8d18e22d042a392c70d0e1e0c047856502e9023e5f18277112a4d940474995932a0232647d3eb253132365a08c71180e1a9caa38a0098f3151c2bf4c71826e13ec2088b410ad215cc4ef40b3816602d47f94a2185fa4ac41804a1994422862636c41f003928865108d851d01318672f817f1dfd315e218842d1a7d304e6098f3891a7234c1804c4986b62802611c0ab016234aa1ddc3bb091d286e347908891bf1a3c84040ad943602b212ac8df22d60952527cdbd1d9a060c73d4a03874640da22fc45f1df928065008a4e934b308c4d2817714062dd43478ebe963f3d0c58f8ef098833104712426f88a609ba620ce4f0d1e391a61dc1791bc930de84e8ffd0d1e42ba617cffd1c4a128c7f64a23944630bc6cf817d1cbd20e614a8838985f05e40bb8d909853383c1d38e3696eb2dd476b4c23a22a3c6a5f7c6e30dc22fba60dc8d305f930669ef8460982f3c5c79983a11e4d304613882aa981f104496c4c0780f6301a03ac07500e213ea604c4190c1e301e03b84fa83e700c40f9460b8c16405a602c22313790916122824d0c912ffe318864304ad2ff631a92f297f718bc6fc4ad1aa0a540c0aa432d849e0cb245bc687116e17a45684bf79e763f7c1d3901297672cd48f9838719252cd659a95d517652fc60148bf0945728ac5fb408f818226f414e80a50056023c1f7925c97f3244c22d4a2b816e28aa5fbca2b017602cc6a04bf5805637ea5f1c45d08162f8a5f8c02d02a92fbe075890e848f093c12381bf122619225f4c1811b012f8e3408be188c2117421083ee943702dc50d40ad815a286a5efc17702fe3bba5eec31706b51ed6745817b1ca902b605d80ac8123024401940a180560fba037c06f0f6a02825ecc051042a01f25ebce8d02fa374a5eacddb1ba12f1678d8dc902fa3a0a5bacf1b02ee3a0a570cde51e8605f475140a9816a02a46f64ad99ade32c46f649e5885e025c03f8de6937b01344de44bb89762792527cf1b1fba0e8c7e54a418436088417c4a2b945602c405c8d54945734ec05a8f1294473b246da81831ce528860be817f1b8d27de69889f71aea05fc6be4a1d809a02f403e4a1ba73a4e6c6e14a199b4239840c48f18942b06640cd807c941f3b5c7418a0b830a3ffa500c28f1401280e7798f5302ee3aca500d24b074a0e8479640ad815a36aa4fcc05113f127f606880fe93f3234c01981a9060127de0c0817d1c011b760258c3689bf0a048b5440d8dba1b4c20c840d09bd27ce7948f1907423cd24f8cfab04023f2a4f5c2df05c63dba4f4c12d09a523ee2c385e111f5279672c8ec302fa366225dc4bb02f205dc6c54831900220c40bb817b1b1d20064f28831100127966c98e5103123b1a4efc9df13ca35cc2168d6a93cb10bc218908e93bf42246b78433213927762a3878293b305048e390f525de430a2d4c5e111e906f6001858f0e4a5082085c1350196042a0ddc23300ab16343308648801b13043df87b10fae06f40dd80550019016620282110e62016213ac0270149090e0d48275082616a4a7f824293ab4ffca3749d38e763512246c2b1070a1bdc246483182f220c24e6c53310f527167a284331a8126f6060807c9377131c19c4407880e32b41ea49af88e611b403e49ad8c6a18bc026805308c926a637c86fd15b1269676b8ef30d1e3c024d1c6370c5e4aba187c715061d267e72e817d1b39265613f84450c91264e3899316931b19dc19443ab8dee0e241d549898e124712170cf7920060b8471c43d987b24512444cebd272a40e22fbc4710b0116f62fb952889631c34444887d076a16f4258873286870d0c387873692eb46645b949698e2a0e1c15b957d2976230c8a2495d8dfa0ac485a49458a7e256a498c0a3053e40f2493ca6f16164d741be48e1a2c643749b345a7846a169a46fc23322f9231e110821d04a1229e3ac93f70dc60b444b1436d87120db22e6c41f0cd246f42e688d88c3b) (q (ReplayFast.packedGroup 6 0x164a259c04d00a62f9a20bc41700a6013c36a86e10c862e945e784b28c87105c6c98053009e019c2c685550aa2154c51d84e50b2626446018515986614544f1459389ca364c029804f0b1a163c4cc89db13ea4acc6014415819a105449c44178f0a190c48784170ad615942b68631243e18c4366875d000a16342c7859318d234446698d27000e0ff4091919319ca352ca5088a5071631d2487c6430ad615b463f47858c8615942b5890e8c871e1432185671a091e160b486430ace18e4318878504921b8c18092830d56333456d47858c86159c2b48c7e8c87190c2b78165121d190e321800517b6190c3c2815f12ee2f944e2855517dd2f9600283c507462f925f7cc4302f633424e2c58123e2464c6184977a94249aa3c2c52f0c8625dc0b58bff000a243c2aa87850f1627145edcc63085e2f6a4e2c093224a0e7466f818118011e1636a86390f1e1e1421489c4921f00141e28c2a8c8714bc6cb816902c2190c371858d0b2609241808977000a163c04c8bef04c230746d08c9f114a31641e591f28c8705a40b086430c62026404d8253121e2fbc8908c530c72190c10e9391050a09d46224c5998ee31640038c6e9a0b0014682842f17e5368e2168d04896712cc4c84da1800a16346cec3cb15ad333e0b18c278942309a655c49d1a213096612800498bb0e1449d4c4598ba30040bc8c44993f32ac62e4c7f98d2327c1d28cd2984b12742518c24932300142c683cb132130c662c8c4302ee30c263bcc590246333a63acc75038231fa637cc6f038231da6cbc00507f60ff467f42eb8d0a0baa6cac5bb132d364e03380651fad363e33a8d829b1350fc6c14d3184260cca4f8cd3113e1361e701817d1afd33166628d871b46060c7314d8782f205dc6c34bd797ae3caa6c2d07b20e61cc480b43db87ea0f6c960846a805300a400f80270472258a5dacbb51e39360e35993ef0d6136062c7874708464de26a9c70928721cda641cd5316911b7610286dc95b73a246418ada9afb18dc91045cb8b9648d26bac033123a48ca492c4e100a624926afc6c90d9e138a262c4cf0989227e6af8aca81a3034444f4c199fa630626b9c249042a06ba5ecc237230606bc44a936517b127ae38a920523350b764f58e1305ba38a26b7d4cd1add29e62f085e914f135be11b866317f62ff43244d6d952e0d2455f4d6ba93607e26b4c341069a2c1254ec37d031e2a726afcaa9031e2a621a1c6f106852656326899499df120c67746bb8bc20d2472986bb25f935466a88a9906922b2a6a2c7131a892f362c382af03b22f326adc6eb0dee2afa2f1c71b0bc52fe64d78bf883df1c942f594f907d207ba6a8c34d1aa1351638a8d448a3b19a428e4d5595fa063c5b74d53975a063c5894d5195960d0458745cd8b9a295a6a7c65b0f1a1d6a6a6c23d1719078616081e09a972cd4aed4d49852a19442f08424907308a441c4d478bb61142203d5d1080d0f8e2ff83e2942328445a94d458e122c126a1c7090e262ce26a0caa309222b9a69fc67f03da176269dc2ad05350c1e3f18307096134e61a0951c9a47315c1be49cb91ae23544e5880a86eb0ac41ba49d38dee274a1f1c3e30bd527ce33c82a12b1901be69189f2808b0114037463d8c6a18f435544438886455a46fc8df1fcd34366868f409a47348c80583a71fb134d668d8ec29a63080c1068fa29a5f3f8c82083a1202d306e4468bf51835321e463825105e20d8a351c1bb04664fca302c6050c0601f234dc4450d461a6c6434d2d810e52e40f580329a53378c77781831d41349616082fc84db09b41ce4d23874a0e8c7e34d0d9a1a2f7e5ef8e589a432fec8934d1b830a399a193c0e3064e043a674cce91e5d1d8e3b18fe69a1b05dc7504d0b837e06ba681cde31d4205f47a043d387aa0f4c03d94da887f1bdc158843e99fb128c72446dfa14a3aec25c90968da71b4c36f833699ef1a140dd4cf580065082204c40f08120f0a591c18f164533ce375934283c708ec0f14cf1a84e521c3574cef8cd23a442844ced87464b0c39b4ceb8dea3a12674cf5b07423c3a670c74723a9336632e91ac99af18d431e86b097d70014219842d17d528ee31c863114761aaa666c1392381124e75c84931df102465f88bf501c20242662ce551b2e05f47604cbf883210543574cb79e7e3a7c0bb8eec99632eac6858bae850f106420a86b283c7078c1434a4d949a2f4a657c5370ed132b6026805308b907be0f78032992737c40bc8ef8854b425ca028fb685470a8c152807c991f0a9c154807c8ed3469414888d50c421da263ec67718fa116a646c65710ed30f661e817f1a411d9e3b38eee98bf117426882f684f3193c8ee426d84da09e43244bb39d262ecc75c817d1be12fa60c38da6933f379475181831de120c64898e08900320c4400899f02fe2fa2604cc0918bd31c6a5c828123310bde64682f7239d2026371880898d71bac8ba48eb8cd223aa19ec6e50679304600b8ee4876336241d849518a5625420dcc0170371085610a8c10906304f441842658e3e0992630c3872af127f608989fc859b108416640df8caa037a24ac49f09291fc638587f098af199c8a149518e8e2542627cc6b189e05ec6924c499d3e3bb40c29078981333840bd8c4697ab3c2473b817d1b712ece0bf81811b19237e46f9070944305ec0c08d9a9437) (ReplayFast.packedGroup 6 0x2e8c23385db0cfa16042f5844f22bd05163ab85e4828719f4965945b07da40b42448912827f0dc4297851f028a04fc0a1847d075a292c5af43ad8a6e12f20a1c6570a6e0ff467981f8827f0514297851f08fe04fc5e88b6708fa050424b868910d22bac42782c10a0a1bbc1a3829b177d04fe4cd8657083e1bd418287ff0286000c1608195032e14c429a813d028204fc2c080eb189e2cf45b2846709ae190411787de8287195c20f87d10cae107c55a838b27ca06540cb88cb119e14c409e817b107e20ac0758f57075a3d0c18e913d092a30a200ec1410dea0ac41c48755003a230c315814288ff05142978a4d028a0e6c23f81948fff2d843e8c141070e007223fc19702f63d0a0a2c14508fe4d742978caf0a6e12f454587ff1c5d12f6334926e88ff051429b81450a5e1f443b7930b1585051641b82c926ba14ac297851f097a14c42c0846717e62f4435f8a9317a619442158727068e226c2368bdb177e462ca1b8103020a357423f8c8501ee04f40a24bf3a69e065a25ec83726ba14bc43d886b10d2223c0ca8bd11526194414a8bd30b920a4c2ed8bcb0e4a19f49a084bd17212fbe1338bbe906f14ac29788370a6216045f78b2f0d7e2f4c5ed85e50c464c74956888c97df20dc32b8531083e065c009813d02f6232c0758f57107e188c24a8e0e906f14bc0ca8b2f106e2fb62f28bd2906f14bc0ca931d02be0d940d891e10eae2efa3e8c87b07fa1e6446d8836868f1bbc20f83cb0bd2099c3e88531068d2fae2a385808d8708a499786c30ea52fa614a85e118d52f9e53a8295174d2f9685482f697bf1d5c5cd4bdb89c2112c17b402981860bda002c00500512e9600295e6898b00142624b8b800a5442136c00504d91a6e002869a961b00148cf4245800a091256dc00519c128ee0028cd893ab001467a4091800a02424e5c0052a2509be002826e865b00141964247800a091a4e2c00513a9090e0028242820f001408341f5800a07d24c8c0052795035e00280d6930f00148a04963800a258a480c005120122f600288bc92ef001477a48d1800a2342430c00510c1096e002825a84f7001413d4969800a5402492c0052a190bbe00282ee81bb001406e44d7800a135a487c00527fd229e00293449053001441448a5800a4e5a046c0050119130e00284c29147001488f4649800a1922373c0050dcd20de3348ecb22062caa419c64f22a520c66aa8b309013041449246db8db62022277c4ef03f120268d18b0a8fbb3f5446190c11d96495c5b747c7975a13b45bd8fd51746232433e84bd0eda1c949b78b128c7f272c88143d9870e0f6231bc6370c7e1aaa3c2cb0f12d22d123b3c67920c91c0632885a28dc71c040fc46398c721afa370cba90a6a2e2a36dc9691145179e385834f0bce1cd236ac5db03451b3632e8237001d1afe5c88535175d167e3b5933526be167a337d35f151d13be5d48b0d09222d0a183c263060e069a258c53707f9069e3758fd5119221f4465888f0c9e1cec33385e116f6077462b82930fc612c42778203034d0c1e3758fd5119221f439d86670bc20c1c0ee46438cd219bc41b46418dd63f54464887d1196223c461864f0e762dec0ee8c5704c60a4c3f18833024a012410181a504624efa282cbd30a6e107c28287992672236c5b191cd110a4cd45e38b2b07062a3a31cc53721a918c63338ed48c3f4f841be461d869207e2272cd0d09ca2f7c69a459f8e2629a22c9c7090e6916462c8859317d23b0a2c9c17b030236622c8c7671e810e361c68bd28b1f35a46b6458d8a6633ba21fc389087d110e221845c8a2b01346964501995a20c2272c17b1a3512ce3359146882f1974404433d8dae0cf21fec52522ce477c35b841f0d7e30fc28040df8df2037a0e3c003038d067e37d859e807700d44c3400f8e92229a003c61f0c3900160038005001e067c007803b000e058c612403b800e00142198beb0aee2fca007c03b000a105c0078d01138a001420b8d07199e001a0cfc5750ae6368a01dc0070aea164a007c0070aee164a003c6d50dc2001c007819f0ab200ea0cfc417000a1634366819f0a2a149c1e58d4f13cd067e2728d9300a6014402784170b1e345c63d8cf90f8e365201dcba5179d003e2598007a99a003c003803b08e215c4321403b800e003c2b88592801f001c002858f0b2200ec1fe864129164944205800f09f2067c31c8631187a25dc64786ae8c83190431c845b07fa18e431880070ab61aac01d864392ee3a221fec0070832163c2c6928329f6314a01dc417000e319401d8d132946003c0bf8c388077105c2ad8d1c800f243c2388007000a127401d419f885a318a01dc42d19fd001e4878471082e31942bd8007007601e40cf83fd1872036402e43fd882e22920cfc41718ca264422a8c0b02fa30e4070805c80771b5437186db0b1e1b342a19188800f105c6328d07024600141fe80070c86243c01d83c50c7218c467c8785033e049c311913d060a0b4c3ee8d170d5e106c15191bf246231cc6638c7a8fbb001c20b858d0b1e52f464a83a7197252843ee8c73038231ea0cfc417187205dc625819f17cd27162178bec9323105c0b749778b1a163c2938d4a921f307c32148a582ee05f4625819f18151e1620b8005184e341a321c0051956164e20b8d1c8a2b013c0298d9309ca2644601858d0a2a))) (q (ReplayFast.packedGroup 6 0x3f5446588c91186223c42791c721ea12b41a5838721762dcc5d689cf060e068c08c8ba286970d2c5a442759ec21404a7995b51dfe09d40bc8df4814301c428f80a10a5616ac29885f307b20b2432f838b0db6167c46a81fb0dea46ca36dc19516e62eb45678e0d17bd197e2a9865d2542434c90f905302c247dc6b185f7885e412a1ecc3d9070e1bd42e58d4326310f661ce9195118643042cf90770cae0f622f9c5ab0aa627ca1ecc5cb07b22dcc2768bac8b9706545a445ab8bee028603885510aca14ac2e5935d0e960b2460386770a0a190427d81390b56197495092dd1146051c05083c1287e1c9438288a68b57335c3598677122e36246c185ab0e4a0ce22e5c52b0aca154403889f3073a01d433b86412b4a17cc5f890a908ba45e42e5921e8c83106431e89708c5701d428045f3873a13942c882752b6915362a880fa8a0b01d460a95b504ea1172230c67708c101c6007854d011e301caa38551253201c43b7861d0a0901c62a880750aca4a648dc807123c614022a6c00f0aa214ac6039547253203ac17b850502be022c60d95bd1aa235144794505a0723cb40bf8e8e8a032f940754495850e363a240c42b0dc111fe74b905f02fe3ce2215c5370a722db220bd07f1e8605fc75140a18cee105c45280c10c6a02940508916882f19dc5f043f9846e4a840b08d7887cf2c445d5818f168d0d1e00195688513041c570413f8c46518c17e40df8cba228a04fc6590c0a1aaa007c0fb001e1e2c2388bea80e327cc1cb400f81f614bc04f800f00e20d1c52640718a5e027c0078bed165d003e04f852b0a5e003c588853710f61e6446d935f1655003e0078537027d003e297809f01f614ac6588bab19822dc40078003263a057c0a3888d06ca4aac0d880710aaa1384a9180df23460fb45d040df8dde236446b887f10fa3beca8b8d77173101c603880df26bd01c637788d911ae21fc43e8efb2a2e351c5cc400f8a5e14ac04f8bab19822dc4658874901f60d6c56682af051215542b5800f0cee0f9c5d0872328b64b2c1f68071091234fc48943e78cee1bbc1a4866d191208b44f585db173203e40bf86591e1a3c7c45286ae801f0d24007901885130d2480d800f801e0e7a0a2c91307ce00ca09fc715259d027e0a2828901f6147c000813f068e027c57d865707b10d1e161800f033904fe1ad95bd032e216c0ca40df8a6217da04fc00308fa1bd420f8657027e027c3a681971196232409e883f109e21f406f8a112a2d04fe32b865d0dea2d9415b8387232a42fc7f588cb0e0e1c64113813f1c6a197c5de4289828a1bd407d852b16262eb4641870f000217941a4931d0026057c464836510fa06c439a8fa10bb611445cd4145828a03ec117800f846e19740498161001d051628f852b01f6051428f88f708fa292c2a68af6828b1bd43c28709136a184c3388cf30e9a05144618471218214c429c86db1062516c8cc83ed03db12240f6850084d323442228288845f105c0ce41a7838601a209fc7cb179103ee07d813f034e2d04353852f0a564984588910716e22eac27683491d6e518c81841a781f61d941a3813f01f61d940d380010ede14ac9308b6d057207e20d3c0fb0eca000409f80fb0a56147c93086f5045e09743ce883108f609a42a393b10b02119c1fc85f5034e2c3a117c5470b02119c7ea88c910fa08bc5318a7301d2291a0d3c94f034e2c2a1fccd2316890516523870314e504fe07d8765027e05121a3c0010d4d051600086a70eca14bc0a2876f068e49645c443478a6a21ec434876d1e4a07e20a2c76524b20512038c3ed2596492422e863500e202320a2c7650002147c2978745028a1a0c3ce8d4d0a6a21ec434884f100a1db41fc8b2b15f20d1c471868916360f149748aa287f33c949628b6315ce1dfc11990250df22eea0a2c14516562c1c1b8c53509da151c85341458a8e4ec42c08467028a2e3453586bb17050516328853510f621ac434888f0eda3c942158a8e827f03ec5a080fb24c20514353813e85170e1c1c58aae827f11f43b786f503f2063c09f828b166d0ae687e80e885171c3c39f9269258e478c09f8a6716fe32945e68b770eae2af20a2c51f24c205140cb8195028214c429a92c70b022ce41be846718ad05ce36c92a0828b1bd42a393b123c6160423381950a6a08bc5348c5714c904fe0b9923f1e4903ee297878f0a5e14ac09f8145174e19445d786690a3e2eac37789e1151a23645cc888f01f60a2c58882b914ea4d745a38629159a08cc89a42b993c2236444787090ca2352462a85c88517278446b887d0692545c3f18c5481f72ebc4f088d710fa1db442788d9111e20fc38489c7138618e45b88bb9084e13b4659836b1e160acc1fc80fb218e120497584c0828b0dc40a242638b162da20a2c145027e14ac28f82630cae1bd400988c9118646a443e90c1173a470c5b68543268246641f685810bb6086427089af02061dbca8b81f884c7051409f852b0a3e1bd47ea88c32182232c447864f0cd2495c15d85310b02119c34885db1faa230c86089e1110e27b45b74145800214ac09f814516922ea428f82b914ee320c5d682630b02119c62b8ba30be64f842ed81a312e9098e295851f0a8614c437a87c716e50516000813f0a56004c465888f0dea2ea428f8bad16aa2e6c0a28b1326ba29dc131822f0516) (q (ReplayFast.packedGroup 6 0x4334950831721ad02de0548db50046059c6f9851b0716149c49d40239a5602a46da802302ca37cc36284331bcd008e06a8dd500a637ac0288db9009e364403180231afe260c6db80b701ca48e40e891051bee16ec86b8f5f12560e2c4ff40e5804a019c1e88d7f009e36440288db9130636dc06a8dd505da0bca05bcde7015236d425184a11be615a46f740a9832602a405b8d2b1db235fc0ba86c51bce10bc2508ded0aca37ba05bc0b71b6e09241d2800c816f02dc6bf80a91db102de0288db9009e260c6c840a980a236e40278d9101ca35fc0548c23016e003412489831b6d02a6169804f1b2203946bf84c10f7e1ec43dd8037022a03546ea80531bd601446dc8025035a1b746fb80ff1b6e0bb408b879f278a0bcc0288db9040200341248d2b27ae02a208bc0531bd600941f9812a81ff0b4c0278d9101ca35fc26087bf0fae01449bf8db881cb0b4c0278d91022a03546ea80531bd601446dc802500ce0bc46db80e501fe0702072c193009e308c0ae8a2281ab01440278d91097e04840da80d501ca35fa06ac1f301aa04ba07fc3f3079e379a06acd2b0242014402784bf1b72080c6c88117035a055c6cf818501aa37d407f87c50ac215746f68def08024fc20f9c163025f04bc6da41cd874200320dac1b51afe0b7c6ef41b585a63b62097c3a31bbd04ae9e28de68243013c6c880531bd612e46f784af179d046e155800c81cb1f9c4fe40b38c7a245a02dc13329da188c06c913d2262131c4ea403f9c662802017c25117f62ff4351400d805e016c7fc85730aba046c74180b309a2003476b803f08b9003602d8ff9016613dc2ae8fff0ae63fcc0068ffd030e37242168fed0862355ca0e80568167016c7fc855d1ffe046c741812d001a3ff40278ca1036a3b5c27f80b31c4a51bc086802d01ca25347f38b8b063a000c7e586a701a60b7c7ee40d3956e14e456740b3823653b4741405b82363a0c0598e2529da02cc712802f09d600347fe81631aae10cc02d40b38256003608d8e83001a3c6c2b6856902b6059c0b28ff91dae355c7128fdd0166047c7f380d30f7e1ec4a5a40d39082034c1718fcb298e3db208dc02f02423b5c08d85571415046e08d8ffd025e38947f981630862355a097cffd02423b5c24f8ff90aba282a090c11b1fe605646ab843102b63ff208dc5611ffe15cc7fc856d1ffa127c712818502ae3b5a02dcfed1942003478d812f02363a0c06c8623226244f44ea84d5090e43e47f3840f127e016c1e881cd100d046e0068f1b02ae3b5c0c285431ffd00be78d800d8e5e355c0c9802f16ea2f14741817f1ffe11347f9800d02be10c47fe400d832600bc5e28e8302fe3ffc226804d001a1acc18c854d1ff90036712802f1d06046c0bf8fff03262f145ba870f09b611347f98121008e00343d287bf09821d3c365400d805e3a0c712872f1aae1b2c0c98bc502fe3ffc2268ff31fce0814800842f1fda1dfc10290011fba07f46ab8f6d05c607fc0068fa30b2a0c6c14081f3284d1dfe21791f71fd9081610582051eda3e8c26fc31b09bd1d3e7ee8e2505c63db4169954323ee330a18cc02f1d061cbc6ab8193178a05fc18c8ffe8e5f00bc741819316ea2f14650815d1c4a05847fe817f1ffe114ca5c941d093e30bc7fc841103760f5218cc44d0631136e01b80351c4a05746ab412187ea11547f7402f805e3ffc0bd8ed71fce038402d86ca805f04847fc802f09aa136c3978e25009e064c650849f1ffa154c07d800f0d66040c4ea950914011cbe650862313aa44f2095c49f1ff900be017810902561b2a017c121009e046c0c9802f01b203847128ed7006e05e46e48fe70e1e113422a8ff31fde150c9ca872f021a0cac4f8858301f61a1c87f472f80f20f3c661470f817211347f9412182421b2e0c98a00863310c47f941219fce4e5471984cd1dae05ec7ff411b9942048c090811502363fe47e58e831c4a188c06c94ed064a0c6436584c70dcd1c16290852717311c0ea5c844511a1001632e80048dc3089448440a981522b6405489e480b3049402c414785a2051c95046dba53e2a9223bc477291d1b1603391008d132ebc575868916cd197e4f38267139119264e8826713dd0a464c58291134d190e0278a228c7f275416089ba897f36e41848d9086230c4439784be8a231a047fd8511243518569308547011e17ca309c47118f117ce007857c8a2734f4289816e8bd714e4785938126bd172e97091c48b7b003c2bd45ab809e4902113c521083e0f1c1138e348b3f43d40a086c513b1001e003863e8a0b0e1c67544ad85620e1433483412afa16f44f588231cc907be2f5805303dd12669af8fdb11ad0ba638a873b0dee0abc1c58341095a1d3c3a886130c2a458c46b87fb2402126417444ad8e2a232446188cf100a4304415934d110a05fc876413f81f615ea071c10f01c604fa0d3c2c5034d0f6634c864886971c94a7c4307924a0d6a13cc34d1aa509d613a92b3150617a4542427594fa29e453d40a18dd651b2038c0710d4e028208cc6f524ee2ce2050c071014203ec2a885650a5601d408c827526ba147c183834b07b204f413c86f50fb90f667b08eff20fe05dc32183a311110d2e28f81f90cae33ca183c5cb070e417a08cc07509d6046428285008233147c9ae8481023214e429b866915022dba08cc4810dea) (ReplayFast.packedGroup 6 0x11e621784790a5e12845174479885e11e428d84a1995a110c29884bd139111e628d8a2e888714fc656442f885e3c84509442f942e32b429f854313720c544cc4391921a27fc0ec896086331c841c88318851b0a344d188bc87e7151c65643d191da046c4b942ff85fe013402983a98a6211721c1d10909f50c361be894703b223b217fc2ff052232b41c18547061a289a1c1c04d00a6455c2118443195a176c032806707064414324867b0c190e0e2a38a2e85ff0a44656804d00a6110c2ed915708460bfc1c18a1f032a27021c1d35f11aa462c1c188d710fa0acc1d4438390f6272217fc04d00a6110c33b82ff00a2019403391050c1a1764198c6c90eb90c66164923685d709240b542d587a21822148c38305aa0a440fc878d143d0a461c182d5195a0a440008531239a23548c588d710fa158c2aa806300a6013402780650a7e150c17f82eb142627244d09157083a191ca3c813d028225fc25a8363063224ea175d3db0f1a24bc1a692a90f82276a16ac065052216dc656800100ce1a1c30783830a62473446c887f11ae1c4439e85630aaa018c029804d0a7e150c17f82eb1382267450f848327b604841b187c113c619342ee89210df60b5419842eb995a150c14880010a62473446b887d11b2223c2f082eb0ca20a4a175c05300a2013414782eb05660a544784383995a0a440008531239a0e0c1d4c5310a7e150c8b3898a870732b414880010a62473433687110ac6252432b853f13821bac1c18c8b12d50e0e1c1875705861fc44d5438380c60134027806506c6248c1c5834d17690cc6026804f17ad0c36298853f0a86274493d89a6852332b41c180010f161e342b1855b0aaa018c029805100ca0ea41868f630ce617f41b085db0d4a0cc4298805300a20094026804f00ce14fc8ab82eb07a210741cf865f17ee182c148842d1d310ea64fd89ff0a7e150c37589b3236e265a1c1ccad0aaa14c4029805100ca019c1f9867b0706289c29f85430cfa27444d385d50c2249ec3e08a2e870732b42aa805300a210bc1c18a1f0cfa0ea42ea43838aaa014c028806500ce11e4509867d0706175223cc5310aaa014c028806500ce14fc33e85d50c2211e43e089c888f349cc765442f8cf6453a1f9c5550a62014c02689f513f6151c17f8a070e123b2c46b887d07e6453c4ff43f387e64f6c8e2892a87e71e344fa85e90f82275a1d4c06500ce0e0e3e0861087031c246764319869a3312186c05300a219cc9f6411b8d0e0184032825d052a046a12ac789258d08667a18ef102f641fa0dcd0070f6a05fc0bb8ee081471c8c33e919926820c641868219083213e40dc89af00fa3d9422d80a3017a030431a825483730c649a0841923320864391867d061a13e499f89af00fa116c22e91730c6a028c0dc916b0d9e16d218cd34123320864391867d061a4c2400b848909f22fe20a1d341233208642d58103135e050a18bc3490682048217ac3a9233a4322179c5cb11590bb6a9588550e55089e2ed8588840b159c007418d8dfa16fa097c52b16ae01540978227073a08cc0c68adb0409063602a812f044e0e6c1ce818d18ba14ac3a38669084625148718cf70f3606c41c28ac115ae29148eb4205870a2b8a0c6c1ff15d504be02a8ab30a56438436b84f1040a089a02ac055031904ae340826480ab0e2c176812b0d02108c3a3812f046a01548f98b55024104be1c3838b025d0bb61c3838b12362b6c11a8944831b49b41c583870a560634871812b154e193c16cc6f50a4e1c4c7f042278e8e0b6429582ed070a0744211853f21c61a1467b8ac1080e367411342ed85b20bb40e88a3f0a5608a40c690e10d16438c095813d15820a5417a87130a72439c55181d306790bb61c282d995662d9c4bf873d0a7e14ac4ad802d046a0bb452f867115b643848718b5f08f22cec14a86fd0e26475c29c8fe511ae33749b2920101ee0b6471f42ed8a7e14ac3a3842321c61a1467b8b3b080e2d441e582278a7241a2102c1ff070a0e2c295897f0e8e0e6c1ce823308462b6c4bb894521c633dc5af864b0f362cec5a886690dfa0f2c0d88e7f23ad07fe936927083a349b457541b58cba0a8481e81a904a5063656d8235031a24ec4a2418d870e04be48d894482570a2c571412182562b9c297812b15ce048428d412b82562b2c295818d15d204bc29f81b4825f14e409741b582424a420c6c12b159614ac090851082571e5c558838702562ba40a0818d0b3e230c9a4852322150636090853524c22afa095c7971562148c52c4121831a2ac4000812b159614dc9398120831b06d4573878d03f204ac565818d0a5e1f0456a81d103e7089c43541d18256125c56541b5870e04ac56590e5000104ae000838102562b9c32b8937031a23bc4a88a3c825f438c55f412b831a36ca090c885266a47345508a3d07062b7208bcbaf0d7e21ea07fc20d04221a4a072cf4318763bc2003c6fd08fa1c54157800681ab107c2c640b78cae31b2054c4d709cd008e6ef80d5070e035405b80a91b6a008c0b18d7f02b201446dc804f1b22260c6db81cf25463e844b740d5815236d401181631afe013c6c880b702ce444c0288db9004a019c4c18db7039e279c1e883cb1bcd02de0548db5004605640b18d7f02ce03546ea80511b72013c6c88063130636dc91c851b016e039445f897e81cb))))) (q (q (q (ReplayFast.packedGroup 6 0x236c3e7849115361bbc3b285b1067e0cdc29b8819028203e41d1818a89832a3459f8629158910ae2a4842a866f0ce419b8303073a08cc138c27104a510ae738852f0b8e1f0428d80010f121304215876f0dd21b449ee81f9110a235c402876d10fa545c2ed84d50a5e171c3748e7103f213043b7851b00021f043c4842b110a23548c593dd0e121b4426d8237033a1d6409e84c7083a3f2226dc76f0c3a0d6c1cd92f51952567226ac61d03f21c242778ac9172a3cf40ce922325522db40e99033173910ae36886cf03f214c4215853709de2e5411b875918221352260c52f0a36000473884c1085614c429785c70d9e146c00087c11ce207e429b8b95002e13561168b9c898f11f428444c18a5e146c0008e7103f24d7c46b887d0e121f049ee84c115922e5486391c50bbe13b42ed8b9d26822db2260c52f0a360004738889703f112fe03183d08813018c20443258582000ca7689cb064a0bf223ac3550392201a1e8c72713a906460c883d0803719cc23a801a897b43048e144b7a3de44aa25ac6f70cae1ad20a1c3ed0a8612840a184e08943150c051c3ed014508162aa856b0ade159c09f401f803e081223cc01f0b79110e00f85f2885f007c30a413f803e04fa0a2c01f0289027e00f809e81f7007c07d400f803e003a117c01f045d01c600f8070882b007c36643f3803e1052085c01f02150f4600f8d748753007c3024091803e0242151c01f05450e4600f8c8e853f007c14f4383803e234a123c01f048d0d6600f8a148683007c4d74319803e2512186c01f18690c2600f890285ff007c2e242d5803e25b2148c01f12c9097e00f85ae841f007c4b141dd803e257a0edc01f041d071e00f81c6834b007c4a84183803e25320bec01f1285046e00f893881ff007ca7840d5803e24ca03ec01f1259019e00f850a80cb007c4944063803e2472030c01f1231014e00f88a080a3007c4894033803e00ca027c01f00f9013612d848e804b1bac327874d119221f4465888f0d72161c33385e103ba2dec38582930fc6008c07f8691024a10749df88930fb6097c0d281da8047199c2f0863128ca1a42010c17f1b4d007e00f802305220134027802100a2268401280d5023615b4293845e80a3008c148804d009e0144221804d0522008c029804f09c215cc40040218522008479080518ae2157c2d54021803e008c1488021004b013402785770abe2002010c06700c613ec4ce852f0042009403290fb256e03dc16a891e803f03540118291003e15b408d401f81aa008c0318021003e0c2407b816f052215dc28d401f85220354028801f0e26008c08d85730aee018429382fe82370134027880081ab008c148855f085d018656189c880a32ab4011c1830a3e007c1488053009e008c028806109c20354384871313390356148802300a2060c28f80d5135a0c2408d8577003e0c3429c817c861b014c026911900ca018c1b1804f1e1a007c3b28d030ed6235486d830d1246053c4bb839c861b04f41a693671382053c4bd4309935a4f6a0bec0d50f1a014c027829100c2138409e801f133a26644c587090cd2053c4b389ad11c24f6c48f411b8a42060a06ac9ad0ec101862b8811a80a3060c02885270a3e26848718521139101460c1813d003e0a44028814f08e2149c4e480d5142501460118061095e04f400f876500a6014402689ad223239a44bb8d810dca1b5c1ce90b90a7201447d7839110220c32030c06300c201940338ad0804714fc0c182910abe147c28d854306120a442af85610ab2009403383cf00a6013402780231e9a05f475b849d1d590c264c5852313410a36acc85231aa1060e0c182910ac2060c1468291009a013c2af8e74851b154c14841838306013c0268bb305220134027856b05ed060e148802500ce055c0ad85730aee0f3c518411b870626b43ad401f80020ea41f9801f02360184032818305560c6403192a30a8e26b41b0923d1401046e1f9801f03060c64790867b00ca018c1ac806105560144146811b13ea255c497890707160d040ec8fa482370194031835902362394474838b06110a360288a1312c224ec1a0890d07220a547ce418387260a3200fc01f1e420fcc1e8896112fe063c50f401f85223c841f983d10cf6119c029804f08f24a1c00f808f03060e1c4a3896701fa3abc75b85471511060e026802300a601440278fad209a3a5c82a84b9132e259c4a586670b76060c15b92ff0a09007e010801f009e255c4b98999070e128407e81551372050472b44798cf6014423c89f512ae241c4b981d9070e3eb223cc11b11da0e1c1cb904487a322bc23c84b5070e0f4225aca130236243223cc06100ca22bc1558021003e013402784a102aa11e45278973052a23b2250c04d009e150440f44798042007c0aa8ee7028226e408d88f8861301440278e971f5a0c24807442f8ac210ba221c561144510be02686428707018c033855907050fce238829087533c84148842f0ab2154c51783f30a4e0ea417f89a6885f0fcc026804f05ed0fce14885730ac216ac4d38053009e0fcc5448eaf096e426216ac36305a90fce02680230522013c2b085731d6e062485343a9809a013c29e90b713a10bfe029804f0dbd0a4614882ff07e611e42178443075110be14882ff07e611e42178cad0a62381415d43a980a601344e883a90329) (q (ReplayFast.packedGroup 6 0x100432686fb0b0a1e9c39685c9075e1a3414b88910f3e0024118427985ae189213ac47d1182148412086fb083e029c05a84011dba21e48e38d5d1102214c13d808109ea21743d68096844f150c250945a8417068476e88c110f2471c6ae852108fa090420f86fb014e100405a94b50f66212423541a18b2a107c29089a90342230476e80a7016a21e444091c710a63574412827b01024dac42041a184f211f42ca89a90caa14841e5841f034221444358825094a09ec6ae840510821f0c410820b086a20f443182272b7214d427a42278342232c2ed8ae50cee11c413a420b834221ac6ae8851104a16544d4827b10821efc41a87bb079611f429084a5080a24f44a0820b0f3e17b4235420b88ce068446585db08d22b9433b82748343176c32a85210796107c43f883f1df610d4806820b016a100c1138083278e0682113c3cb0caa20fc806841f0a4210d405a84670b2a26a449e89410b0a1d4c1e3866515ca11ac8e4822710862bac3d6827b1096471ca5a850684f711f429083cb104a047c25242798caa14841e5841f127a25042c2887b04ce002c8f0886b10d21e642ed820b080a20fc42788cd086a40344128467016a047c3cf87d303421d4c1e3866515ca09d61138a0915d5089e000865b0d55001e29b800681a714dc06942158dee446a042c7650002005c0424119802e2d8a042c0850d062c92042c215168a02145b18535095e046210ac085115e0854113901d15f1089e10a81510109085604288af15de0ae45a34085810a4a1c00b8b3a810b004c457928715da2ce41a486eb0e8a232446188cf10fa471c415808509d60854963844306fa064c95487e321da2ccc59b8a0d154d0856298854110f62cc2063c22714aa14ac5ab822714aa08545298a61018e0e7429c853f20fd031e1138a550a5609d452f8a5d042a294c27680c700061e3c2938013108e23243fc8a5684eb297410a8a5309da031c001870d058e353c52b8f1114b5089e063821514a629741138a61062a297c87d852f0f1a0b1c2e68a5a844f1d9400080c721f6297c063821514a629741138a570daa24d2113c21514a6383452e40c794ba08545298a33069a3c2c45982270002298406393b106f9031e52e821514a6089c00080c714aa120c39f8a611466161c31686a71485031e1138a6114ba28cc1a6821514a61c342a088b914be1cec23d800109da3c2c96380c711660df452d858712a618b43908a42844f08545298a5d14660d342f54215842a005c52f421594ba089c10a8a5b095e21642ed85e10b11089e0958a60842b09d452b8227095e39a452a8a09119621fc10a8a5c84eb089c13a8e6914a909d60eb8a6114e20df432b8a5d0dd614948d4422794ba075c5308709090a23cc52a42159e0a089c2c541e583ca342a0f9c1c50b4e338c0f2959683c70e747a141bf89761644a6c899083171a1449840179c4e005a09dc06309d101e618d8806802f49942158017028e1a1c331813b0316026c04c81e30b8e1f043c986c90da2067403c955517b222549b28215238200cc1ea81be81f322dc090407983e6005c09d81e30b8e1b440ce91290316026c854825f02ba056437486cf0d9210ac3e0851b0132419c0a381b104920f4c03c82750ae203e213ac6870c0e09d45db865104f2119c22e85310576236446b887f111e21f42ce85a304f61c2470f873484f72de428e8b9684f319a48a98995113243044f091a3176109d633482750ca2388c290806b22c6236443f888f1df62e5c1498b9284eb1a1c14a827480f30c0c36886c900f2332c0198cfb00ee06fe1668c9a80f31b4401881bf00f107ce00b813b03c6171c368819d0d921e4c3e086630316026404d8237028e10ac343874303e6460c181834b00ca087c98441f3a6ca35cc8ac8215238251fc19c89550211078e00b813b03160584865418b802e051c215868702761d0c6b7936501ee225411b866304b2086c02780c90a5e05d209dc0170a5e1e4c2e386d10d9244a49ae835b0cc610ac82c887120ce19a411b814704be1a1c3428fc900a257440f9810f1a8a458c46c887f04f2158c2ad8453089e34fc303818b027609640d88ac31df62c245b48cc1172d04ee04d815d1ae604ec0f1804e84f3419c2158669002e14bc3c9935d03e635148b188d910fe41647e495d1028e01442e386d122520d6c11b825f0d0e09ec04d81591ae6460c0d8827900dd09ee21586690cc64d746a2916311b2223c43f865120b208dc12f87431ade096414781b10d2a119c3af827995863bec29c8b6883e7005c0a38fc900a21a1429785c70da244a43c9935d046e10ac34386630e86150c1a2827b07c211040f98d6f053a0a7c1ac84f90af507ce04d81591ae615ec0f184f909a5062e236841b01f3156c22e40798d9203e403c949f07c2326a07cc04f07de040c27c85431abd005e833854901f2005c5a2853701f2005c3318549168a41645a7842b03e621ea00bc52f0b8e1b3c36487c101f204842a4842b070a12b48728b0f12ba2dbc8728b970d0e0f2c2a180170f6e181c8248b9e81f3152421586ef20b2130407c834d0b6203e4314842b0bc20df42ed8a8d20b21bbc334827909da4d0459940f98cc610ac29785c7151a1b4436490590e1219a455584911536458c46c87ed01f2176c45b93e1147212cc0e9834a81f319a43848aab22c6) (ReplayFast.packedGroup 6 0x19e40da41d18e4e18fa0d9c387137d06b63338be880931164024403f899e00fa02ac74b00a9067e353842e82f31e2c30941778e9235ba094c23503c9007e2b7801e823b047c42040ff8262321a024c0c104dd00ee024803a81bb04a406e40f1829600ca06acbbf00122eba068c2df1c81033e72682df206d031680d90770e62420205dc2dd05c102be7518ef1030a41fa025c79b097d00d601a8e97015e033c79c81d1009502be0579055018a41341fb805b1c7a02d424f905b006a3a5c0898037019e3ce40bb8ee718264114214800d01760344182800e819f02bc82a805b1c7a127c82d81b3015e415402d8e3d093e416c2ab803504863a5a062c05b015e035205ac0af20aa00d474b84b9209a016c06a40af816a3ce401a8e9700b638f4609817702fe3b9c822905f015e10a42a89053001a416c1d3900f094604e4825841103fe3df410e8a1d019d02ee100820d040e3eb480784df1ef902d601a8e970ae615742b4905320be416c0c28ee702b2033a057cf39006a3a5c609817f089a417a02dc0af016a02bc02d9053006a3a5c0c2856120bd016e02d80ae816b055c77340af806a3a5c79c80b5015e00d40af905b02ba358c609844d0862414a05ac1771dcd02be01a847e809705fc82f403f8816067c928403580963ce401a905f120a05ec8228ee7085200fa025c04b015e414c02dc16502c605e2025ce3d00b602bc82980350af202ec77388ff02ce358c05a83dd015e414c02d90550802548c826804b023e00dc094882d0f7a1e8ca92884101e20f3c169949e8177016c01a80af02b615e2057c56d20b6016c82a849f1c7a15b482d805b20aa335424e904b081e4b24104405b8ad2416c02d812929da38f4251950f2095016e2b990530ad204a425784f709a241341fa805b00a6003405d8179018a03fc48582251f5a418434785bb08d64b041ef405ba08a403c268904d09ee15a482d857320a604a466a805b1c7a04740bc80af01fd05e682d80cf8862358a057c1fd00e6335402d8e3d006e10b4218904b1ac6033c05d80af1fba4b346ef40cf87ea012c3ca882f2a4a44e201ac0cf0aba033c01a81791ac602d42b0905282f3033c0b381631c7a05e482a4035a0aa033c01a8d6302c6033c0b3905b093e38f201ac035209a1364a7680d5aa4623fa01ac1ad1dce00d413c900f20aa03543b883dc841353b413a862281ab09e480780cf0252083410880f11fba41842fb80d520a506b606794f702ae415471e815b02f3127c82d40cf8a860824118904d08aa08c4826817920aa099c79c854303a206b4a7680ce82f308c482694f71dce3ce40bc84551bbd08c679c823129ee3b9c13c900f02f253846ef9045004e0e3c1d3800c84f3150c10442318a8653b482a83f71e72012c2a181d1019e08269ca9044819f23fc06780f1a01e082411840cfa0aa38f424f905b11fe403c01b8f3902461e943d0880d0f7e21d4822832705fa09e4067922b07a647dc2ca9061027e17ea067c0f106a6033c182810e84f30d34276852f00e22b02118c2311ef909d61e8913c84cf100422390528487061482f424181f615f2118d00f19aa080c10682111f5a3f74121906083ff090411881fe84831564829840307ea418482684c92a8107fe74b854303fd08c6a7b855d0aa205bc266806c83ff10440ff813309f507fe208855d1e72074494d8e3d0362403c915833b12f9074605c80ab20a611346ef41b382b63b9a0d0c5210a4e2e820cfc72309f504fe34380fa822f09cc89240b79a5202dc0c381851b1502de6cc81891cb1020e333944481030e2c8e292b5219100e60ff81d0801300e40a38237002e148420f847d0012176c0d0859501020b24950813d0296357443580831c6a19740f7921317a102060d086fb0a4211f41e58009007202dc25284ab046e005c32a841f0e7e02042f48729033e06cc43f8e351df6197416d86f317a1020609f81a108fa002400b85db0e7e13f41188081165e4d045c885e310d2045a040c1a10df614840048039016e10dc51280808463068437d8521001200e405b8437002e2f2c5028080827f11f429081a10df60f2c0048039016e12ac11b80170caa107c2c2873f0bba04fc0cf81b310fe38d477d865d05b62f4440588c91b9506ce37d858511961ea48ca82af165d04fe00485dd0072005c290847d0342482438c80831652357409e8414816f08dc00b85210796195420f847d0bb61bec2c2873f10a2212c427887f107e38d48e388c91df64034317865d1aba06c404a813d04a24a8486693f7055a1b6416487a7226e174c05b85dd0e322ca205bc013179500e60d0801700722d9c0048981130a0202041c3cb0df621ac434879910fe213c4668efb09560b8c8ca40398fb2230c425883b001204fc2cc81a10366165c01c82b10df6107c05b847d0a424034412827b094a10d405a82e3080a082c3cf87ad296a025c0418cb48417005c516413f8fb221e477d40b78a4a0e248ca40818a420f2c32a841f0df60e2c3aa80b71196232443f883f109e3bec21e8fbd04f606cc0408403016a483a00ec5230039029e29a8b4a8013099c29a873f0342082c23e88c104ce148412086fb083e029c05a8edd10f2471c6ae888110a6209413d808110c62274441882b09d6119c29887870d0e09d409f94b50f561eb424b80090d820b6c13c40098326))) (q (ReplayFast.packedGroup 6 0x2a6a12ac1ad162e06bc12a41ad835a097c12ac547163906b612f80011632095458d825f163a1a1c9638b150c0e17841568035070e2bc48f192a514922c2429281ac855b2c6454d835b0b65095658c825f163a1a1c3c4825521f62c543038a9b06b617842d9425f802e0ab458d41af963206bc3848b090a6e39c48678b1a835f06bc58d85290f1a444c54d825f0c522bc2156c1af09622c220d7c52b21c62bfc089c65705b1019e2a1814323320fb42508c5b08ba13849fd8478807f00fc1564037822600da01fc03f050e0b0c2388d7d0eb21acc66b80030e92019c17e95410986131448b40678266057c27d84c30afd00fe0d782c3007e057c950403f85860ab43a4800308e215fc26181af2546036c15c8031007e019c247403f835e0ab41618749000611c42bf84c325460ae40188297046e44cc12d81330dce0b1c01f9156858f04cca9a863c8573036c02882c308e20a5c11b913304b61d2400184c3026601d42699156855b11c410641af85860c0417591ef05860bf4719842906020bdc005955280f31d241e882c30eb244cc03c81af0296018a14ec1571176087417e429784421ff2142c2fd06020874aa3428386aa0d5c02742818bb616c2023c935061a4ba201bc047006e495213dce4105c63dfa12dd217294a09dc115c65d130d087e6cd81891cb5072e83c81891bc103fe141941d050900be11982570c6600ba07ccf7b1eee0b8c80440f1846e03fc3ac92a301f22f7407841a98fde42b40bbc42d212103c60bb95550cc23f4c9ef955701fe4fdc11b875905a2016c04c8033002e0b2497892a30db21b9446281a90efa03c491d82ff180e166c16640f18dca1b6427180f10c7206ac06986da835305dcaab805b002e1e3c8e58577297230620bbc23701fe1d64168817725464fdc02d809900661b940d483d303960f341ac41a988420f0a0bbc0ff254608dc3ac82c90352016c9fb82d1013200cc00b80f90e920ef4196822b02ee1dd43c741a9826a435a0bbc05b046e03fc3ac82c901f21d249fb82d1013200cc1de832d04561124a0e86d102ce4a8c1db824f002e4bc40bb953b0b4a15e460383eb055905de10f85c32b5103fe0ac805a81f303e402d40cf819e00d207cc159219903c601a80f90019016e07f81a9111a08dc02d86d90eb209ec6bc81770f1e03c20d4c27b046e35e40bb878f001a00d402d86d90eb203fc8108251074235843c7800d006a0e84500815b206e10cc1e9902281f30e8481c40f182ae280202dc0ff04f6094411b8d7902ee2fec810828101e203e418188670c0e1e3c14e805a81f3218412881c325460a0413d82371af205dc15c40f1846e35e45fd902104a21d242ed80f910ce174418181a900064a8c430825b077e03c207cc28104f608dc6bc81772042094414b80f92546070c43082b981ea057c0ab814b00c61e3c817429784f605dc11b8d79204206ac6a54281846e35e4810825117f603fc446830310ce181c13d817705021e3c14e8034850309448108bfb046e35e407f888d0606219c13d81771a9603e40d5c38b0f1e00d207fc27b046e35e40bb878f204209440d5875906f6231c5fe8bfb0e920a0407f92ed026a4d741b1947b0006070c4b4825b029600cc1df846481ff408411b8d7904f6231c12881ab06f61d6471981770f1e03fc1408749052e4d7415c9149038625a40a580630c550ae607d8174852f551c2214281863e551c976844284f708dc6bc817717f640849a8827b05021b6438f87730e3a1d642e082970572231c97642b9a39651ec0ab888d0c0e0ab61568d4b006a0e2c07cc0f91ad50ab614e905d1bba062474a429d993a003214bc23705022fec13d93510db21d6438f85c10ee6472c14b95e90a010a5e1408bfb04f61dcc500428197f62d043be427b98a24b72077c13101dd09e617c83010582551a13ac42d0b324282133c0fb0b05098e1318a3084b3197412c4263893e1ce2118c3911fe908362c1800b0b01009e013802d0e4e20220f4c39d07361a147368339041a2f8206fc531002e18e406f823108e209bc1318b6b03d2099c35986010bfe0d62131c01704c507a61f181e906b109be038857e8463005c31c8b7309022dbc384823084cf099c5b7423184622dca133c28f16e62bf438a84911662099c31c82e901a60b0c0ce82a104621202133cb730a5e1f0455c8b692812120206fc74b01be1e3a118ce0522c9037e3c6863916e62dbc38486570cee099c5b5823114c619c447784b51662034c3a480df045e051c1e081bc84cf1e34131c63916e62dbc37586570487149c8d4423188e208c415087f284631e3431c8b7304222dbc33b853116d2098c2ed93e115fa12441748b3101a60b0c98e80e3080e149c1e58fa11d5206c40bf88bb1e0508465b786eb16e61c2432b851f0ade159c8d991a9001e230c5b590c112f2298c23193e10bb6098a106c28129a9081e2b2856d01f502d6053886b10de0d74361400b8a8e081c05a85570aa203ec295852f0aaa14c45d7887b10d221f45e98543071a2e440058bbf05ce1142103c5570aaa081a05ac5570aaa02d4103c54300e102d629582070aae154429785550a62150c5b887130ed6235c43e8bab016a0acc78585db1975081e2ab852f0aaa150c0388ac30e121c4c5c641ff8d4e0e5a0fec003124a34920f2c6770119034e3b280d2836b) (q (ReplayFast.packedGroup 6 0xdfe00b8be686f7005c31c4379802e19ba1bbc0171a990dd600b8d4086af005c5264353802e2cd21a3c0170f7108f600b823c868b005cacc433b802e490a19bc017177d0cd600b8a288663005c57c432d802e2c42194c017160d0c9e00b8a74864b005c535430d802e2eea184c01717190c0e00b8ab285ff005c5d542f9802e2d1a17ac01716e10bae00b8ba085cb005c57142cb802e2cba13ec017178d09a600b8b2a84a3005c547424d802e2f4a115c0171525089e00b8b828433005c5c84209802e2d9a0fbc0171795079e00b8b88831f005c5934171802e2a2a0b5c01717a1051600b8b5e821f005c5d7410d802e2e9a081c0171785040600b8aa281b3005c57540bd802e2b32043c017173101de00b8a7e8097005c5a8404389ca16446048043009605c40b58219040a024c06c8205227a53b4104848708ea08ac184404b802e010c03b818f1812164427294b906fe012c0fb8039025e040411980ff017a021c081810c817b005c2c894b90086012c1bf818f09ca30240fb8101025e01dc0878038810f52e40f380bd009e07aca0e8087021214540288409028907dea0e808729721a74192810507a2121c0318515248904060258591297202f4a0e80431812139411980ff03d6068c32e82692a7e1abc10781010751012e00b859129720dfc043804300ee063c60484e504aa09240258c1f03ed012e34e804b064907de00b859129723024124879b283a139401c812f048a0144087c105021b037c83f40438b221394311816b02de302402182050431010ea5c8255008608ec9fe91d3221a4532021c255283a52e4086827d0e06197412986af041e010c40a890e821b42f4a5c4077802e164427287f52b42188c0b594b9250a153c087810d005a01dc0fb90bd183d068e00b8c1e831f410c797817b1dc5063639282c11a4a53b42f8912e82530b2c09441139dfa42b40c38df281d3009437e847b01d21c3415883890c2e0ac41c4940713a6230c313950a81d3009423d86fd02262d040748541258e17d423d8b210b0e1c5c32b89d281d30ac41c4873b01d22c3c2919195119206343c88b2082270094158838908f61bf408986c71659044e01280e988f61bf42fa4025802e00941138121049a063c54b8aa30226068c5a092670d9203a2012c017049a048408981a3044e063c54f808f152e2d04276891512222a8c3a085470d021e448538a9d0a6a009444f851f0a2109361268aaf0242044c0d18227011e2a9c2768a9516821bfc0cf424d844e2a9c090811303462d04126853516b2227a126c121152a089c55380fd084e215c00b81fb00262aca113c1210226068c38f8b410a8a1e02089c12102262a541138cc1154d089e00b812102262acc38482268227005c09087091a82044c113c8f3192e227a089c017024235042488113152d068e55a818f154903e607c824c81d3004c464887d109e149c0d18e0d11c603a42ed83c51b8a05420f6c22723320fb42a181ec8423005c10841ad802e1bac12e833f0d0e193c14a8c1f001a225416291f90b9224d4840889d035a218c2ce81b1116a0e5a091c12304a10b5e00b8bc716460df215fc14b25410a5e00b80fd165d098e6748f5b05ae0e9c7e6425787b2095a118c673009e1804118407d857e25640a7850d00f908463438c1e81071c2c04141c782661fda0dec471243e45a47b24177a15a05dc84f415584c628c467e908a810717840414123852e0d1a06fc5390a6e037a054c61f018d017e16081bd216607c4054833c804f4d4ca76816c801f003c2aa800c801f0bac0078027001a14ac297805f000218e49688b8d0e262b0a056c53726a9017e6578000804f003c295852f05f20bac28f800d0ace000401386f5042214e43899318804f18e45b895a31755003e00682f908e212bc29782eb0a561a1c28f856f0ace003c0a18123004e14dc00040278ade159c0078727028619dc238852b0a5e0004035802717562e84377866d234608b446c88d717321ae443e86590d5e176c39a88ab116223d419f82d107ae074c37283b9038e117419a93ab0751009e013805f1e2605ec0c08fdf1da2370c0b0920706f235e202fc6f5004e017c78a8c91004e19dc002814505960fe40aa817b1da5017e33b868700be02e40568a2b010e05a40a28e07224e1684b00405f88020c14235884900d6147c02f91a1173d017e28f84f30cae004c8d488c305ca26c4860805f12f20d3c493838705e9048e78c8ff106ee3fdc200812308d62114424885f09ea1bbc000935f11ae235443e81fb112e46cc4e189c71742179c02f42f9840a0032170c55705c10bae5a0800c85cf07142d386d127e9039e20f80e7032d0b8e0a0837485c3154407d42dd8e1a120c64080a685b753cc2be41f3846a0b2c0f942c58bb617a449a8150842f02140634069858a1af40e18069042e0d1a16cc68b0af651ec19440b5883e02d216bc33f074633a2168c34d15990ab60ab82ac858f1a0c8b042b9830a061c6c642ad8586369212fcdcf1dbd095615094b8835f1a1c44a40d781ae0c920a8c1ad162e05440d78b1c82a306b458b815103ae2bfa0a8c1ad162e06bc58e878b02a22c6c32d8255066217e20a8cb190e7606b458b81af163a1e2c33a870d0dd613b423d815116121504a1692c70db22c542c386570a4e1d34464884f10fa343c1b58f0b0a76) (ReplayFast.packedGroup 6 0x28e19f805500060e1c3b483150a6201c4066808913c2328c2ed8b371e46031a038d19907da050c05184cb1b5101161c38005022601540d881cf0026232c43f8efb167e32bc5a940438cae1bd423e80e6801f044c02a8043008a0374007812501f601c427c84f7053e0e7480d83a31e8504960058055109a044c0b2815b1a4a0e6c97880ae801f280400781650742349466440dd808a010c32e80dd1402059c2b68bfb0d610376022804302260a841ce82a70cba002c80d8ce720fe0e8c4c38f431bca056c0c38ef0808b010c06e80450a4e280c7ae40dd801a0e842939036808b044c0218055109a000c293907d1a3e0e741cd8277058234940ab804501ba117a021c055022604941d08043074600141c38527034605a41ce839b0542024c69281631e2d05a66978f3f0d4a15d42b18d8520f22d1429b8b648087002c2b3856b0ade08140078479054234941ce815f0085049602a81130346149c092800b0ace15ac2b784791a4a057c0b48093073a010a092d017073a0e6c15080931a4a3f140b1881a800b049432e87470a56325c0028319161a030a092c113070e07440928b61170e07b6702935e824b193c0e881a30dd60e1c08980550a4e1d3446488c3109e21f486089e10a56325c83e8b3d024a0e6a0e8c38702262d940fc86f50c9e325c6a180cd0a722a4206bc7470d3a035a092c2c1033d044e1c3808503b10156092805503b249b202ac11305160e1c1c584b100a904961c3838b00aa044c1458085096200e2089c38b0242044c01c8387071623dc02a4113870e0e2c02a81d7154e446c3758120808b09740f681ff0582044c68a8df120f20c74195832f04be3ed44e2820303a2135c8519095024a0fdc10f80451ae1087e0b18d248227087c08982279bc2061c776421f989a061c606411383fe0cbc16081ed138a135c22e81ed0aee044a0ffc4930572087a0f6c1ed1d8a36bc0c38f5883db288464941d9879a06f65a081fe82070e1c338810306d2230c35b8750837311c44f941b388e2019a011c70b004506962768f0b08f614ec254419f86d614ec785417986da23541c489bf236243620b9c1a310e503360b98b390612067c09e81b9024205e40fc84dd1186430487a80cd171e05cc59c8309036614c46df80de82f305cc59c80cd171e0c240908d5b02f219740de8b790ca648bc43b88c314d2430487a81b3034a037a0dec173167203345c7830907562c140bc865710ee29a42318ca7170106e60668b8f02f205cc59c8309006a068c0dc865d061208cc87482a116f20f5c129419f819a2e3c0bc817316720c240cf803518c2068c5bc90e903733234534419f82e62ce41848121033e195c21f419f82e62ce418481210562356c0bc861b23a105e60b98b39070e0c22066cb4102e62ce4066830882e700a45c7830902e205cc0bc92a50ed22dba0bcc30902420ba49ae8b0482e729a40148b8f0ce205c418483c916de195c29283fd03f20c2c20a41718792037a081c2290ce247b2061c53f08e219dc4c682d900ea0292046cb41033d01ce0d19312805313c4383871f0e3a1c840468b41079a1dec1c98173088613ac047854b00e607e43b7802902e2040c08680fd03b20d2418987c88053110c94c802904dd01ce1e687210e3e2d043bd817308864a641c9871d007e01cc038817880e70d6c1a281b91e1a10a40618073215100a601480ea80e701cc24a4189968211c45f1857882e70f341c9817328f61c8438f93770ef62d04046854b055a056c1ad81bd03da40e40c48dd483db0a346a88535215906f61ad8e8f051a3aea0d6c2ad25f1023604683930db24b72046c7450db21c1c38f871d0e422d041e6877b0ef202340d6832514ca29a4533819f0bc2020495082ad146906b63a2871f0e3a2d041e687790ef61c8404681ad06122c140fc81ed1a7204820d6c7450e3e1c745a083cd0ef21dec390808d035a0ca411386bb03cd06b63a2871f0e3a2d041e687790ef61c8404681bd0b1e0d240d6876e837b1c7c3a2871d0e422d041e6877b0cae1bac3bc808d037a2c045818083852a020a0dec7450e3e1c745a083cd0ef21dec36c8721011a06f45bf819f2a3a4a841568aba837b1c7c36c86bb05da25641c58b6d157a14943ab851716ed023632e8477011a06f21e6cb4113b90bb636c92dd0ee600d20f6cb8114d207e43ab82ed16f1015602a8aa880cf07b403341e183464982076c1b101da07821e3c001021e00445a480cd870e00d2008c3d3159e00449ae8a77078e2ea414a875708ea00041e6800d112a0aac8ac80cd07aa277a1e3c3d3159e0b0c087875725462e6c00083c711760f5e0d88fa080230f4c567801107a62b3c1eb8471021e43a43b38b9b0bb6162a1ebc3d3159e043c5d4875717362d545d643d3821e0e2c1e7c00100690f3601a83cf021e147c1e683870716057c5a48acf06ca1d5c1e381b117362ea487985e917590f3e087815b006a0f361c3838b16924a8c56743c7806a00fc1c38b48852f0a5c10c43c39d6223f475443bf82c615a42b9857500db01b44ef43bd8c661914129402183120082168c18327f2070c9ef83010222146200bc01705a10a3600b828c8357005c0d543b9802e115a06ac01701a9068600b81a0876f005c3714039802e00e2097c017025d0ebe00b8bee874f005c382438f802e1a221c6c01707cd)))) (q (q (ReplayFast.packedGroup 6 0x4c6211874711a2068a095c66103e5049633b8640823f00a40ec405f8006017a08ec5270771046e11d81b4822b00142f7411387260b1a06fc76501bd04365a09286820f0fa42ec40f39c0a1daa06bc005079d02c60fd8527232901360268005012f068c01a401d828200741c482b10c3618641b9888b0a0d01ce01d8034809b068c026926100e607e40b5809725a20432039c097021a01cc29b816a812f325c026407383c20136039810d009a025c0c781e70a720452039c04d0a6a079a026c073028a02c409e81e701e6043402682e526ce204c40b879903f20ac43a086f105b9013603980b101e6035c0b58bf5012e063c39087450006013441440d7816204f40f380f3021a07e406b935e81e701cc0588097031e03cc08381a3006a00ec1ce958b0631041e0f380f302d61c4c0588073028a04f4172812f0562044a079c097020e063a039c0b100e6053c0864073812e063c039816b03ce1c4c29a80b1027a03ca058c097031e02c43e6816a822b05ac083c72102e502c60f38539155a02c408640f381ae1daa058c0b103ce035c9ad81e681af23548c592888163025c0c7814129be051204bc3050162025c0b540b183f233040f3409780520eda03fcf2f1bae410a03cc7090e260332024c0d906ea0c0a020c041076100265b9800916f9010678682df13ed00f66c38e0e807700bc03c811b1e860e8c80d803d02c2057401d80491a7a0924020404982ba0584673814900fe2b8420b941d0a26091201ec11b1e860e8c80d8079007a05d4024850f0292105c03fc0d72555012603f808b023600f401d8079005e339c5fa92110706105c125804880ff046c7a183a3203601e40018ce715c2041c253403d82363d0c6b380b10746406c03c800305a600bc07982f11efe04741f88097029a01fc08b91251f6200f40e081151d45025e03c80f3005e025c8929371240d025e03c811b1e860e8c80d8d6705e23dfc07980b105a601fe6f2807f012e1ebc3ea937f1f620c84570411d826208847a18ce7137a37940c0828920fd046e017807902ae29040ac8d6702b641f41ac8431086641c4207906c80f3046c0ab807882373d0c1d1901b01de01e6720802f02360b7c80d8079293e014a03cc02f0076046c03c824902ea0014097838505f20f340058b5b0071046e01d812f000a02f408d81610a4241f208dc03b025e001405e8d67023605d41e6800b16b6036208dc15b20fa04bc00280bd08620f3483880d90ac22d6a01dc00523de00ec80d9373068900ee19f9373096d00be092811b0ec63d0c09a802f118e0d02017c00502361d8c7a181251ace0034095907f079a01ec83b907121f215e42008e4102b614ac08f8ef106f600ec08e80671f620b4c03c802f042504ae005856120fa10c4838412582361d8c7a1807b20ee058c7208167093e41f208ec3ff26d2047208dc1cd2035044ea41876a81ff2b84a7b80e481f703ec1e1407b833615d42b48573026e01ec08d822109ee10441df91c104f209244ef407b822615d401a8153025615742b9813700f6550c092949f01fd0496359812f0072003483f88df0a6e0dfc1c38b4280f7044c0cd812b0aba15d42b48573026e41fc03d8359121608947aa86bd11be04940c1848080f741fc03d84f708320a1c16888df090103fe119819b06b2242c07f88c6824b04dc0cd804727b215d42b4857309ee325c14181248227054c09585750ae60e744f9823302d205c4a0b93d9022505c60a9812b07360c7c18e8575006a15742b48573026e00e4097817109ee28641b189df0252058c0ac8099032105c606f817708224a6a089c15302560e740b485750ae627cc1cd819b0aba15a409b819306aa0a0c16884f708220efc0898481035105a60cd855d0442096c14841538aba1d2407882370192046c11084f7293e4e141df935d04f2051c44a81c30496083a095c3cd02560efc3a2855d0aea054c110821d1fa61df436486d90dae0c0418341538aea0d643539384824b0f340d688df20fa0edc29184ee822731044d284a3186d03ee1358433085a34da051c7250ba10226002803480f309ec01a407183963a7a032c14300ce11c43b74011890a437c90d813d0a3e26da007c03f055a4c72002c0710022003c1c58079011235440908765000a019456280a30b9e4e0c55b80e7959206cc56340659532051c11b87490cc20374028820f00ca33dc5648ac70d7628da06ec661046e0b3c11f81c50b4e09c40ce40a3801e0e2c04481211c1a2b12044c0050cae01e40088765028e08dc3a482c3254647bc3ab8069073e0ab415f86f500661a140288a3b0112351405185311521028e0d1824104de071c14240898a86101c166407980220014007935d05920afc038865701121d5c37a8063014629cc5368e0d14c5018e11b874907a201e40e1806281471d941ca8b6f0a4e05c44c940898716003c002807126ba00440908395146d01c66578011800a01c49a8935d219604f40078005032e0042038c00f000a01c4008815307161b6a038c029000901562379184808b0aa48fa400f879200160228387000a149c007833f02260154001873b0dea004c464884f10fa02241e38b6508fa06547858531167a01c41be92a9076a34ec5a94089870e001429386570dea004c46190c1119221f4022800f067e46a41be80a3168a3c2c04481b71661) (q (ReplayFast.packedGroup 6 0x44cc0a3802d073e0ab40348033006e024c0918211039200f40af813f2a8e223201ec17501ea016c16687e50b36099a01bc0072546051c0168069046e1d5c3a4816102ba22341b2821d270a551c12783d5041e08440aa402d800e4a8c0a592a5046e44cc16981470e924d7403184750d3a4d4c00e802d013605740ac94b9009e22341b283f104920c6c12780650422025c01e8bd5001a080414c83a5006e39ca032c749041d00b63a48007254a4a8c0a58063003a1a749a9847526ba051c11b802d00ca063c10740658422016c170862b027d016e0ba834100da099a016c00708ea4a8c0a5806326ba4a9411b9133028e1d240ad815703fa0eec1e0802d0422277c0cd81830ac2016a016c2370e92063c0b5825713bd001e11b8083008a063c0038065005a047a032c74903ca07d48e5402d82ee044a003c083005a035c03281210116001c37a807d26ba02b453986570ce2090c25a8b9f028601e203ec0d7010600b403280070116032a003c12101160bfc23e807d000e09a203ec2c9254204f429b850321e201f2032c06501ae1c240748ac301064d741ad8011012605dc1018749040a06740168237031e051c2f582f5056a083c210824702ba058411f80dd02360a1c3f582dd18e2525c17640e9810608bc03280d70e12020c0168ac305924a8438486ef031e005c19385eb12f219c417a88d911ba354c43f883f105613ac078818f028e08dc3a4816b0512083c2a1857b083a147c869925b038a021a032c0d70e12020c016801311864304074822f060a01f406f89790a6e468c0328a6e81d31bbc00988c910fa232c41f86570e920814049935d083a025400887350e6e176c17684670872127421d40d781ae0f24087824d01b20d3404180ef185a08642a180e881e3064c9b0923c81df03bc12640e98e92051c0c78237041e05ac022935d0252079402a8359009e13e4000820c819700441ad80052012007c01a4083805203a40d583c90106032c9ae80f1075a0ae2078c651079203c44f088d9111e1c2416482bf028e109414985db075a07bc17540f1875a0bfa065c0cb04d2020c38a83c902160bfa065c08301d21bc400885b1002203c404180e9022217a42ed83c9028e0cb404382af0cc2278406588d719820afc40282f5061e1c8c0e985d705ce2552088c709021719a456f40f1810603a437880110e120f242d885e115860baa041c02907920cec074810f049a194407881f701060b2c23e88fa81071bc4014935d04560d3404140f180521944074824d0de2051c07882c926ba0afc115834d0cd60a540a181ef0432176c386944481e300a4077c5e5059503a60758121079203a2075c211011103a601480d90e1219a456f80bc81971b4436c82c90b5901f6164895926be01f4045c5270a420bfa03ec2c926ba25649af807d015a4cd4539407da66a0de201cc08b026a032c03d810b02d601f4236834100a6242c10e80eb06aa1f3407780f106960e74342903d0896111427083bd006a06ec01c80df011203a2077c129063103ae0458135068201f41ad821d01d60a7436c91db04fd03ae61084f10db21ab4091408b82d6081c03e857d07e6022c077835b022203aa077c07d08e611b414180ef01d5022e0b5820700fa15f409c902f06820874239808d02620c7c17b850101d6112c045879b027504c61ad8365073503a61a990b080fb08440b5401b831e006c1184031866609cc570402d829e063c865807d043d00761608031005a069c0e186bd06020c8c24782ee80230c5c09883450dea00a4012834d15ee03a4158801d0b1e00446a8413182623544ade8caf0689025e3438096809b06cc026405580aa01320c4c189009900fe01f804c808b011402640c3818601320dcc1b90099003e007804c85e31a1c40742ed8ece0132118c2310099095e12b804c85d31a1c3f0425584aa0132170c68705c1099e343826684b3096402641ab8d0e06aa0f2c1e500990b9631b804c840f1a1c103401b80360132095c6870255046e08d804c85bb1c0c02642d989320132168ce79009902ce059804c813f027c02642cf892a0132163c46100990496092804c845f08bc02642b98d0e0dfa15ac41500990aae4f9804c8553362402642a7a0a20132151c63d00990a861d4804c853f455c02642918d360132146cd2100990a2e66b804c851328ec026428799e20132142c2a3009909ee65f804c84f30e440264271850e0132137d58d009909ae63e804c84bf0f94026424b9b8a0132122cf65009909068ae804c8127024c026423b8bf20132114d0e90099083e107804c83af075c0264225856a013210fc9010099076e0ed804c84271a1c868420591a201320bec17d0099080eaab804c83f754fc02641f9a5be01320f9d1270099079e228804c83c3487c02641d9a44e01320e8d1d90099073e436804c839b17f402641cb8c0601320e3c601009907062ff804c836f1a9402641b58d4201320d6c69f009906a634c804c83471a5c026419d8cf201320cbc6770099065633a804c832319cc026418f8cba01320c3c6590099060e34382aa82ef0a8402641738d5201320b8c6870c0d05ae238804c82d30a9c02641538d5601320a2c6b3009904c664b858f2b7a14fc0988539073e41fc00f81a30187030c345808b15a504c664b8d450b1e0d1437a8539026206e402680050935) (ReplayFast.packedGroup 6 0xdc377807900061cdc45990c1015d000e00680110692000c19683290a4229444e6815110d2061c4324023801a00dc000824d023a0cd41059037213a423c1a7835107f647241e580b9066e3d7409b809e802f00e403c8023002e2b0c17a40178dde00e4006803708f600bc2f580b7002e236446b800310fe213c43e87330bb6092c04383cb1df603b4254402f8072003401b8521017d008e03c803915860bfa00ac33f002a2d0401c8023023a020c29385210bd60bfa011c139002a13ec208800d2a82301c8a4855b0ace263c2b8807b09d6000c125803916820cfc01186f50026232c464883f109e010c00988c910fa0f1c47380cd108e2e5a011c0391682000401182ff017e0bd2011c0790116425484d90ab211a3d6457a83b3017216e41ed401d8c6618ec0a94015801a04e4aa08c0700ea1fdc4c784fb028a10446668361007200544ef82490006092c18282d305ca063c00d81530c7600740e7802303420e9c7d982750a59008e7cc8fb7054a077a00ac13909f600343fb85510249003601c8015001a0014327866900463a1493f88eb1196223c06f84b100d64d042ed883308ce019a014ca9902862b1a011c6f5001b00e4011800705f2005400680bd0c520bfa011c3ad002900360118029005e11d4006801504fa022402591a3126a236401d830c805f1a7400a8765000e0e749f091bb216607c40c6818b0dc100a60118029042211d401a802f19ce01cc02f818305e203240724029804611d4014804b84264ba40b840298422022484040238046022400a8765000e0e6c01185db00724d0406f80e3042219f401a802f20fe01cc4cf82e908aa1752011c01500522364447800d00460a3c14a804b00a23cc41284051875a00e4043404b802a00a446c803b90fe3b72014d52900d20aea011c7010029003600a89e10422236401a888f004600a41d0800d058a1c02006c015042200d4014833f074200341d189e111b2223c003876508ea1c042ed808927c20e740f181af00c20312014c01513c2235c43e80290dde164a014c0150046084401a85cf13c223643f6800700061d942ed82c5011224d434e93e100960e7403b8839005e406c01d8ce7013a06bc02981be8047001c3b284910692012c377828112690056075800700520d5c01480150cd608ac33381f72376022c04240158052005403e8039021e082424b886b0ca221bc1ae86c3045621a443e888f0d7221fc2a18685028607dc3938651049a3c1437785a900460cdc36784890256014203ec02906ad00560148015073600a400a82190596082415b808b0072043c0a08483225a200c16582190e360a5c9a680d901c6000475140158052022c10c82090ca201f4014821904121d04328808503ee161c01c810f083e120c053886b10d21d4c000803506ce0054377824c811700e41bd4085a7c2176c0f8867f0e4a00a410c82090072041c087841f014e21bc1ae942501b239f41d7407d845600e405a810e8053036c01c80dd042e00a403e832501160c9a03ec7cd00fa00e41c6407d8072036c04280dd042e1f3401482b70116125c437835d00fa0dba045c08d011503763e6825d072e0f3206dc10d037a153a06bc16b058d012e025835f0411032e2bf94f70419030e3228239046a12fa05fc5eb09da1bbc23d80b711b2235c46a887f109e462c15e84a5139a021c1e292e9002d02de25780af86f64d7a04dc2fb0ebe05fc07d408f842209ec27d4039807239a436b86e50d9e14fc295848b155a05340a48423150e0f2404d8747042202bc20b8157006a04bc6d289f9067900e673486d709e21b943678423150e0c6429583c901362ab429f874704220e741cd81eb015e0ce481a8039011d02be4e282da8137108c3a3852b150e0814061408f80f615e2044c5db126a0d4a034c5370a720cb464b83288053022401b8029168200d408f88af021a09a41988329011e0e14080806905aa0dc41c640899682022204bc007072d023629a814109061c3415b8fe901fa44b440188570621022e17f86811682099404685470f9a03349bb958304d100de01480368107149c29082f4806f151c01b403d8a4e022a01bc0370106075c5a083cd258e00f41cb82770311022e290838c806f00dc5a083cd0aae15b401e82ab072d020e01b8b41032a020c2b6826e810b05040424083806e066404185470115024e0e381c1009d022e5a0816b0af1020e5a081d70ae654d40a240378a8e075c5a08083007a110c94c80370116036c90382f681172d0401e8443006e075c94c83cd100204cc1cb827704e213ea01bc1d7168200f42219299079a1d140458801072e09dc01b82048117075c5a0803d08864a6411d86d9258e0f34603954705fa0044786842902d60b3a041c19516b900860108d0280fb00141bb406d8dea1d32032c0052081016e2728c49015e15d4032907500b635940b1849f1c7d016e03284e51892016c218906e80cb139405b819900b602fc05785751892084403e81851dd601b40d182a1093a0194774845b082653fa03ec4e500b602bc2ba8c491d3a3a6c24f8dfd02c610c4699406d988e139405b80bf015e08440314065893a548c7744063831e0bb40f2405b8aee02ba01ec72103a100de222828a804300846c581811ccd00ce1478c17074a3762016c2df2031001e01480072546052c1618757046e))) (q (ReplayFast.packedGroup 6 0x34004801f006207fc0ab80cf0aee07e2018c00d0ada15bc0a2401f803e2ecc013c80102be010200fc00b00662072008c007001a004c00482ed05a60d6c008803f003e405c80d80270a6200e401880050a4a02c403b88d502f24cd4063404382ae03e201fc007001a004c00482ed00a5009e013800700a1009e00f801305a600441ad8d59004e057400982d306b6002401f8249017500fe006803b832e07ca013c01f00260b4c008835b0012009c76d90172032016c0bd86231e3e38a42ba95f8804f003417282a30075007e00382d3003e004c008835b001200340a2806b2035004e006816a8013002400986f7004e00fc2928b4d000100fe00480130bb6001c01c80770e2612340408b44804f003400484af002600e40b58197007e08340cc819b013e024c013807701be05e40038b3f022a0df2013c009042a004e004800f002614cc2ed82e3004e001c08c403f801212bc00a4027807e4d7a009c0090bb600e4007871305fe47149c0807a801300340b582d3002606dc11180090a86009c106841909f226f422e8c1505ed009e00681b7035a150c111816b032e06640cd8359013e103402a8987114a07ea004c5db0072002402180cc801300342ed803905a603340228009010207340134045819a01e40404043801e01f401fd3811311004e006803902d6065c2ed800704de00fc026803100021bd400988c910fa149c32b8243131202b45cf403f807200c400988c910fa03344c48000807b012c83e403b803a0a2201bc0070063005c007803702321c2418182f90062564c46b887d1312176c01d80a90cda011a01dc00f0ce2011c01bc00f002e00dc09080bd0e122b0c0074037801e18a41c2800f21ca0bfa018c00f002e001c1c68049006200dc44288d521b600eca128118807700340078049006e221446b88051782074c43e82af068622a42ed84ed047a209c11282d6806f003c1348629066100c629b800e805708b40434017801a00ac007801705fe1c2401e8007071a0b0423a869d03b6021c01b916311b2235c43f884f10fa067c17a8031009e097c78282ea806f0034007866d006e0bac17a87250a720b6201bc00d001e19b402682ea806300340618044802f00ac007853724e6003c44280168057000465780050056007c01e800700a24102015c00d00ee00ac160869d000e00f423a81db168a05f45cb8103022a29cc0428b9e80570034018869d00561bac03b818f08ea05dc11482330cae05f4129804505da06c40498fa104862e4a018c01f007a001c0288064805700ac04b803d003e0192015c00d00ee0b040ed86eb0cae0034002803d0ea2230c860870912f2232442782c110fa067c465883f10fe063c5318a6d018649fc310925a804f1c2c02b4017801e47343b5933526be09f43898346801f005c033803f00860004030800d001d005e01c803f0056005c003803700ea1bbc23e849700da21a4160884f0535005e00b803b0056017c0398031004e00340a086ed018606c412c4031801a017c01580170076025446085df009a00c2013c007006d005e2578017095e00ac01f8027001a00040b58197041a06640cd809f1f72017a023c11915e60be201ec039000e00f434e8039001a011c003803d0582076c1d386550df201bc0d084750a4e00040be852107960bfc384808312f20c9c042c2ed0466011404940838322235c3bb884f10fa176c0d281f305ea097c13c406f808e00e400685270002076c1d38521045a0bfa023c06f033200340cd801b0072068401c8527000e148401e807505fe0b0411683a7008e47ea037c0390a3e00d4293800d000e148401e807505fe1a7423a86ef02fa160c155857f09d601bc2988380804f009c045407d804e02ba03dc027016d012601380488013009c0044077804e0f1a007c027001d01d6013811c80e7009c06a406f804e078a036c027071d01ae01382a680d3009c1364067804e0d5a030c0270bc9017e013833680af009c5c24053804e0e62028c0270735012e013839c8087009c165403f804e093201dc027043100de01382088063009c0fb402b821e009e0068036802b00ec018800d032e159c015818f02ee023c099816f0062003401d80750056156c2b38571032e283c0138177031e023c09682ed0bb609ec04c8b410046001c1cd8039180e00542758bf503ba07a4383803f06f601ba01fc6570a4e01b405088c3019a12f4000403b80622d0401180070739009e04d812d004d00c6011802f801a00dc00381b9073900ae60385730aea15741ac800d0249008e603800d02d6008c2ba855d024a0d62011c00d00ea00ac017855b01fe008c0dc90a8805f00ac03a801500421394854800d02ee098a015c00d02d601d4603812d29e627a4a7684fb083200ac12280b304d6159c12a87828057002c0b7402389ca156c58f4017802e008c603841106b200e4006816b032e13ac02b855b005d008e20884fb025a301c1ac800d02d601d40cb801500ae303c2cd91392a46156c154802b053e029412d8030802f00e4006803702d6005427580230ad2159c2a8812509f600bc00b824d04321c3400382090372003401b822b031e07842ed82f30d3a0362017c00d006e00bc1ab824d059600fc2f2402f80f200ba011c039001a05ac03a8197002a13ac0118079002e00be00180cd05fe14cc9674003801a) (q (ReplayFast.packedGroup 5 0xc0038005006a00340048657002e1bd40008243195e039a003c00d001e00dc0018543009a001c0058537005e41fa005c00f05fe00ac1754007801a150c0b58197000e061c0f3809f03b2072c602819b18be0832001c00d001601dc03c80df0ed6235c43e8011006e0bd417f84ed0566000c2ed82d105d608b40f380868023002c03b807901be03ca005c00b001e01e4561400b800a32bc1e74007800e13e400a4007801a06640088009002604840058007000207b400290c91186430401c83052346002406985370051002e0058039006d002e00681990021001e003800b002706640068039002e00460b5820c800f0024003400b8012002c003c0070049002e27c81330272223402880228013003401c818f0012002c01b81e08017149c0068009003e006c004801d00160044006819b0332063c003817702d201040be8cdb00c600f40068cdb0352158c01c90790122089a008c56f02ca010401a80d12035002e00d801100260104169913d0016007400c807f1af60b7c6e64019801614ac00c87492422302200cc00d0182002414880628027006c00e82d3002244f4005809d008201fc0098e0b05be3c7a009c181005a38fa008c0270022010477681d51e7d004601c800d0036007401080270062001c00980cb036a06a4008812701c234f2008c01b01c20044004810900ba12bc01c8a1b0146024465e8c0d1a12319c68c80ab0e62006402c4031801a15ec0b9857c804f003400d802102ee030400994b9215215ec8f8816c8043003400d801105a604b400a810509ee03dc1428021004e0304a5c8c98804f003400d801509a213341224021801a134400484cd0aca159c059401d85a6098200dc01d004e006c16991c1033201043f4800b0041007600680130036009c11080090182096c0bb80632152007466d856f001600ca013c00d0012007e009803a80370034004801b003e004c0a2401f801a05ac006801f0182006c004801d00c5006e006801b003e00440098031004e06d40d488a5066632dc3698273174900c600680090075006e006801f0012006c018816100260a32018c009003e006c018800b09ca0034003804b05da15ac120401b801a0044004800b004e00cc2b6856f02ce006c17282588067010427240278852045c199401f8066007c0058026803f00cc00f80410fd100ce00f803f0066158c2b78071008300340038177009500fe0068199003e15842b6817d03fe086c0214033801a002415180d7001a007c00d800905ca002c00680f902c6096200dc00d00120074151819b033200440c780070482006c0348d30803f0034004801f006615842b181448067) (ReplayFast.packedGroup 0 0x72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40043 : (runProg 6 (evenMask 217) (s40043,get4 s40043 0) p40043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h38 h42 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u102 := (R u38 Z1924 38)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7687 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z4705,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z6066 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z7050,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z180 1),Z3782,(R (R Z7796 u31 31) u64 64),(R u1 Z180 1)⟩,⟨Z1172,Z5302,Z1172,Z1172⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6449,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7235,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z522,Z4237,Z522,Z522⟩,⟨(R Z1339 u94 94),Z5476,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2316,Z6658,Z2316,Z2316⟩,⟨(R u121 Z2979 121),(R Z7397 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4417,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1498 u94 94),(R Z5808 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2505 112),Z6901,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3260,Z7540,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,Z7710,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4725 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6138,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2728 53),(R Z7109 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3830,(R Z7842 u64 64),(R Z304 u39 39)⟩,⟨(R u86 Z1212 86),(R Z5324 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u42 Z2151 42),(R Z6492 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2900,(R Z7262 u31 31),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z563 4),Z4282,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,(R Z5500 u124 124),Z1375,Z1375⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6702,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u121 Z3038 121),Z7436,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4616,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1617 32),Z5830,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2598,Z6934,Z2598,Z2598⟩,⟨Z3352,Z7574,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R (R Z7737 u31 31) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5207,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2004 103),Z6246,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2747 117),(R (R Z7144 u31 31) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),Z5388,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,Z6525,Z2213,Z2213⟩,⟨(R u57 Z2922 57),Z7296,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4311,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1395 32),Z5561,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2430 112),Z6787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7458 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z892,(R Z4640 u124 124),Z892,Z892⟩,⟨(R u65 Z1703 65),(R Z5863 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6974,Z2639,Z2639⟩,⟨Z3418,Z7635,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R (R Z7768 u64 64) u94 94),(R u68 Z160 68)⟩,⟨Z1135,Z5234,Z1135,Z1135⟩,⟨(R u103 Z2027 103),Z6318,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7190,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3962 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5412 u124 124),Z1302,Z1302⟩,⟨Z2237,(R Z6592 u31 31),Z2237,Z2237⟩,⟨(R u121 Z2942 121),Z7350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4364,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5583,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2489 112),(R Z6838 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R Z3208 u94 94),(R Z7487 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z942,(R Z4683 u124 124),Z942,Z942⟩,⟨(R u103 Z1796 103),Z5982,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,(R Z7005 u31 31),Z2671,Z2671⟩,⟨Z3505,(R Z7655 u31 31),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7693 u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z4710 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6082,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2714 u124 124),Z7071,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7807 u64 64),(R u65 Z206 65)⟩,⟨Z1179,(R Z5307 u124 124),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6456 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z7244,Z2865,Z2865⟩⟩,⟨⟨(R Z541 u79 79),(R Z4242 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1349,Z5482,Z1349,Z1349⟩,⟨Z2321,Z6676,Z2321,Z2321⟩,⟨(R u57 Z3000 57),(R Z7422 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4590,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1507,Z5812,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6907 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3293 112),(R Z7545 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z7719,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4729,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6158,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2734 53),(R Z7119 u31 31),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R Z7848 u64 64),(R u4 Z335 4)⟩,⟨(R u86 Z1224 86),Z5332,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u42 Z2160 42),(R Z6497 u31 31),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2905,Z7268,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨(R u112 Z2377 112),Z6716,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3060,Z7441,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5834,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2602,Z6938,Z2602,Z2602⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,(R Z7746 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1114 86),Z5216,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2009 103),Z6262,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2752 117),(R Z7166 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),Z5393,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R (R Z6533 u31 31) u94 94),Z2220,Z2220⟩,⟨(R u121 Z2930 121),(R Z7306 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4334,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1401 32),Z5565,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u103 Z2438 103),Z6798,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7465,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u86 Z901 86),Z4644,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u42 (R u38 Z1723 38) 42),(R Z5867 u124 124),(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2648,(R Z6981 u64 64),Z2648,Z2648⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R Z7773 u31 31),(R u68 Z164 68)⟩,⟨(R Z1153 u31 31),(R Z5282 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u38 Z2046 38),(R Z6346 u64 64),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u53 Z2808 53),Z7194,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,(R Z5416 u124 124),Z1311,Z1311⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨Z2946,(R Z7362 u31 31),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z696 78),Z4390,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1453,Z5790,Z1453,Z1453⟩,⟨(R u112 Z2493 112),Z6860,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7501,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z952,Z4689,Z952,Z952⟩,⟨(R u103 Z1803 103),Z6002,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2677,Z7018,Z2677,Z2677⟩,⟨Z3538,Z7663,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7697 u31 31),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z4715,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6094,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2718 u124 124),Z7084,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R Z7816 u64 64),(R u65 Z218 65)⟩,⟨(R u32 Z1187 32),(R Z5311 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u42 Z2137 42),Z6476,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2880 u64 64),(R Z7253 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,Z4253,Z546,Z546⟩,⟨(R Z1364 u31 31),Z5486,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2334,(R Z6686 u64 64),Z2334,Z2334⟩,⟨(R u57 Z3010 57),Z7426,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4600,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1592,Z5816,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7726 u64 64),(R u65 Z33 65)⟩,⟨(R Z1044 u22 22),Z5193,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1939 38),(R Z6194 u94 94),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2738 117),Z7124,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R Z7852 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5337 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z6510,Z2191,Z2191⟩,⟨Z2909,Z7279,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z586 68),(R Z4301 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1387,Z5551,Z1387,Z1387⟩,⟨Z2401,Z6749,Z2401,Z2401⟩,⟨Z3072,(R Z7445 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z864,Z4631,Z864,Z864⟩,⟨Z1659,(R Z5854 u124 124),Z1659,Z1659⟩,⟨Z2609,Z6943,Z2609,Z2609⟩,⟨Z3376,(R (R Z7604 u31 31) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,(R Z7757 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5220,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2016 103),Z6301,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7173,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6558 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2934 121),Z7337,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,Z4346,Z644,Z644⟩,⟨(R u32 Z1413 32),Z5575,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2481 112),Z6818,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3181 u64 64),Z7476,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z914,Z4648,Z914,Z914⟩,⟨(R Z1762 u106 106),Z5871,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6989,Z2660,Z2660⟩,⟨Z3488,(R Z7645 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3753,(R (R Z7786 u31 31) u64 64),(R u68 Z168 68)⟩,⟨Z1160,Z5288,Z1160,Z1160⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6370,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u53 Z2821 53),Z7200,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4220,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨(R u42 Z2256 42),Z6618,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z2950 57),(R (R Z7369 u31 31) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4406,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1471 u31 31),Z5794,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2497 112),Z6878,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3243,Z7514,Z3243,Z3243⟩⟩,⟨⟨Z961,Z4693,Z961,Z961⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨Z2681,Z7031,Z2681,Z2681⟩,⟨Z3546,Z7675,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7702 u31 31),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4721 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7091,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3826,(R Z7831 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1202 32),Z5319,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2143 42),Z6480,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2894,(R Z7257 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,(R Z5496 u124 124),Z1370,Z1370⟩,⟨Z2345,Z6696,Z2345,Z2345⟩,⟨(R u57 Z3014 57),Z7431,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4608,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1601 u96 96),Z5826,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2576,(R Z6923 u31 31),Z2576,Z2576⟩,⟨Z3337,(R Z7563 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R Z7731 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5202,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u38 Z1947 38),Z6218,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u117 Z2742 117),(R (R Z7128 u31 31) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z5384,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z7287,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4306,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1391,(R Z5556 u124 124),Z1391,Z1391⟩,⟨(R u15 Z2420 15),Z6760,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3078 u64 64),(R (R Z7452 u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z888,Z4636,Z888,Z888⟩,⟨(R u65 Z1692 65),Z5859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z6970 u64 64),Z2619,Z2619⟩,⟨Z3412,(R Z7631 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R Z7764 u94 94),(R u4 Z155 4)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5230,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2023 103),(R Z6310 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2780 117),(R Z7179 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1294,Z5407,Z1294,Z1294⟩,⟨Z2233,(R Z6578 u31 31),Z2233,Z2233⟩,⟨(R u121 Z2938 121),(R Z7343 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4357 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1441 u96 96),Z5579,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2485 112),(R Z6830 u31 31),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3198,Z7483,Z3198,Z3198⟩⟩,⟨⟨Z935,Z4678,Z935,Z935⟩,⟨(R Z1787 u39 39),Z5966,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z6997 u94 94),Z2665,Z2665⟩,⟨Z3495,(R Z7649 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,(R Z7791 u31 31),(R u68 Z172 68)⟩,⟨Z1164,Z5298,Z1164,Z1164⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z7227,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,Z4224,Z493,Z493⟩,⟨(R Z1335 u94 94),Z5429,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 Z2275 112),Z6638,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7392,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4411 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1487,(R Z5804 u124 124),Z1487,Z1487⟩,⟨(R u112 Z2501 112),Z6890,(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3255,(R (R Z7522 u31 31) u94 94),Z3255,Z3255⟩⟩,⟨⟨Z968,(R Z4698 u124 124),Z968,Z968⟩,⟨(R u4 Z1828 4),Z6046,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z7038,Z2691,Z2691⟩,⟨Z3564,(R Z7681 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R (R Z7688 u31 31) u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6070,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R Z7052 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z181 1),Z3783,Z7801,(R u1 Z181 1)⟩,⟨Z1176,Z5303,Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7237 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z529,Z4238,Z529,Z529⟩,⟨(R Z1340 u94 94),Z5477,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2318,Z6666,Z2318,Z2318⟩,⟨(R u121 Z2981 121),Z7407,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4418,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1499,Z5809,Z1499,Z1499⟩,⟨(R u112 Z2506 112),Z6902,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3261,Z7541,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7711 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4726 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6142,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2729 53),Z7114,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3832,Z7843,(R u103 Z317 103)⟩,⟨Z1215,Z5325,Z1215,Z1215⟩,⟨(R u42 Z2154 42),(R Z6493 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2901,(R (R Z7264 u31 31) u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z564 4),Z4284,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,Z5501,Z1376,Z1376⟩,⟨(R u42 Z2354 42),(R Z6705 u64 64),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 Z3039 121),Z7438,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4618,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1618 32),Z5831,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2599,Z6935,Z2599,Z2599⟩,⟨Z3353,(R Z7577 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R (R Z7738 u31 31) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1103 86),Z5208,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2005 103),(R Z6254 u94 94),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2748 117),Z7149,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),Z5389,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z6529 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2927 57),(R Z7298 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨Z1398,Z5562,Z1398,Z1398⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6789,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7460 u31 31) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u86 Z895 86),Z4641,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1706,Z5864,Z1706,Z1706⟩,⟨Z2645,Z6976,Z2645,Z2645⟩,⟨Z3420,Z7638,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R Z7769 u31 31),(R u68 Z161 68)⟩,⟨Z1136,Z5277,Z1136,Z1136⟩,⟨(R u103 Z2028 103),Z6326,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7191,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4190,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5413,Z1305,Z1305⟩,⟨Z2238,(R (R Z6597 u31 31) u64 64),Z2238,Z2238⟩,⟨(R u121 Z2943 121),(R (R Z7353 u31 31) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4366,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5584 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2490 112),(R (R Z6847 u64 64) u94 94),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R Z3209 u94 94),(R Z7488 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z944,(R Z4684 u124 124),Z944,Z944⟩,⟨(R u103 Z1797 103),Z5985,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2672,(R Z7006 u31 31),Z2672,Z2672⟩,⟨Z3506,(R Z7656 u31 31),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R Z7694 u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4712 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z6086,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,(R Z7073 u31 31),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R Z7811 u64 64),(R u65 Z212 65)⟩,⟨Z1180,Z5308,Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z6457 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2866,Z7245,Z2866,Z2866⟩⟩,⟨⟨Z543,Z4246,Z543,Z543⟩,⟨Z1351,Z5483,Z1351,Z1351⟩,⟨Z2322,Z6678,Z2322,Z2322⟩,⟨(R u57 Z3001 57),Z7423,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4592,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u32 Z1513 32),Z5813,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6908 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3298 112),(R Z7551 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7722 u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),Z4730,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u38 Z1926 38),(R Z6166 u64 64),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u53 Z2735 53),Z7120,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,Z7849,(R u4 Z339 4)⟩,⟨(R Z1233 u96 96),Z5334,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2161 42),(R Z6498 u31 31),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2906,Z7270,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z580 68),Z4296,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,(R Z5506 u124 124),Z1384,Z1384⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6730 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3061,Z7442,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z845 65),Z4628,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5835 u124 124),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2606,Z6940,Z2606,Z2606⟩,⟨Z3372,(R Z7587 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3707,(R (R Z7747 u64 64) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1115 86),Z5217,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2010 103),Z6278,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2753,Z7167,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z378 68),Z3877,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R Z5394 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,(R (R Z6534 u31 31) u94 94),Z2221,Z2221⟩,⟨(R u121 Z2931 121),Z7332,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4336,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1405 32),Z5572,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2439,Z6801,Z2439,Z2439⟩,⟨Z3158,(R Z7467 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u86 Z903 86),Z4645,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5868,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2649,(R Z6982 u94 94),Z2649,Z2649⟩,⟨Z3460,(R Z7642 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R Z7774 u31 31),(R u68 Z165 68)⟩,⟨(R Z1154 u31 31),Z5283,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6348 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2810 53),Z7197,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,Z4198,Z436,Z436⟩,⟨Z1313,Z5417,Z1313,Z1313⟩,⟨Z2242,Z6606,Z2242,Z2242⟩,⟨(R u57 Z2947 57),(R Z7365 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4392,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1464,Z5791,Z1464,Z1464⟩,⟨(R u112 Z2494 112),(R Z6862 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7502 u94 94),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z954,Z4690,Z954,Z954⟩,⟨Z1805,Z6006,Z1805,Z1805⟩,⟨Z2678,(R Z7021 u64 64),Z2678,Z2678⟩,⟨Z3539,Z7664,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R Z7699 u31 31),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),Z4716,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z6098 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z7086 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3805,(R Z7817 u64 64),(R u65 Z219 65)⟩,⟨(R u32 Z1190 32),Z5312,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u42 Z2138 42),Z6477,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2881 u64 64),(R Z7254 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4254,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1366 u31 31),Z5487,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2336,Z6690,Z2336,Z2336⟩,⟨(R u57 Z3011 57),Z7428,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,Z4601,Z758,Z758⟩,⟨Z1594,Z5823,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6917,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7727,(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5194,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u38 Z1942 38),Z6202,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2739 117),Z7125,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),Z5338,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z6513,Z2194,Z2194⟩,⟨Z2910,(R Z7282 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z587 68),(R Z4302 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨Z2413,(R Z6755 u31 31),Z2413,Z2413⟩,⟨(R Z3073 u64 64),(R Z7449 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z879,Z4632,Z879,Z879⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6944,Z2610,Z2610⟩,⟨Z3380,(R Z7611 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,(R (R Z7758 u64 64) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5226,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2018 103),Z6302,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2758 53),Z7176,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨Z2225,(R (R Z6566 u64 64) u94 94),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,Z4348,Z645,Z645⟩,⟨Z1418,Z5576,Z1418,Z1418⟩,⟨(R u112 Z2482 112),(R Z6819 u94 94),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R Z3182 u64 64),(R Z7478 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z917,Z4673,Z917,Z917⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5872 u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2661,Z6990,Z2661,Z2661⟩,⟨Z3489,(R Z7646 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3754,(R Z7787 u31 31),(R u68 Z169 68)⟩,⟨Z1161,(R Z5289 u124 124),Z1161,Z1161⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6386,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2833 117),(R Z7201 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4221,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1329,Z5426,Z1329,Z1329⟩,⟨(R u42 Z2258 42),Z6622,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z2951 57),(R Z7387 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4408,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1472,Z5795,Z1472,Z1472⟩,⟨(R u112 Z2498 112),(R Z6880 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3244,Z7516,Z3244,Z3244⟩⟩,⟨⟨Z964,Z4694,Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z6026 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R Z7033 u64 64),Z2683,Z2683⟩,⟨Z3547,(R Z7677 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R (R Z7704 u31 31) u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4722 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,Z6118,Z1865,Z1865⟩,⟨(R u53 Z2725 53),Z7092,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3827,Z7837,(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1205 u22 22),Z5321,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2145 42),Z6481,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2895,(R Z7259 u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z557 4),Z4260,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨Z2346,(R Z6697 u64 64),Z2346,Z2346⟩,⟨(R u57 Z3015 57),(R Z7433 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4610 u124 124),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5827,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2581,Z6928,Z2581,Z2581⟩,⟨Z3339,(R Z7566 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R Z7732 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5204,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1948 38),Z6222,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2743 117),(R Z7133 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),Z5385,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z6519,Z2207,Z2207⟩,⟨(R u57 Z2918 57),(R Z7289 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z595,Z4308,Z595,Z595⟩,⟨Z1392,Z5557,Z1392,Z1392⟩,⟨(R (R Z2422 u39 39) u48 48),Z6781,(R (R Z2422 u39 39) u48 48),(R (R Z2422 u39 39) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7455 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4637 u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u65 Z1694 65),(R Z5860 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6971,Z2623,Z2623⟩,⟨Z3413,(R Z7632 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3724,(R (R Z7765 u64 64) u94 94),(R u4 Z156 4)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5231,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u103 Z2024 103),(R Z6313 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2781 117),Z7184,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5408,Z1296,Z1296⟩,⟨Z2234,(R Z6588 u31 31),Z2234,Z2234⟩,⟨(R u121 Z2939 121),(R Z7344 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4358 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5580,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2486 112),Z6831,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3205,Z7484,Z3205,Z3205⟩⟩,⟨⟨Z938,Z4680,Z938,Z938⟩,⟨(R Z1788 u39 39),Z5970,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R Z6998 u94 94),Z2666,Z2666⟩,⟨Z3498,(R Z7650 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3776,(R Z7792 u31 31),(R u68 Z173 68)⟩,⟨Z1165,Z5299,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6434,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2843 117),(R Z7228 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4230,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1336 u94 94),Z5430,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6642,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z7393,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4412 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1495 u94 94),Z5805,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2502 112),(R Z6892 u31 31),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3256,(R Z7527 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z969,(R Z4700 u124 124),Z969,Z969⟩,⟨(R u4 Z1831 4),Z6050,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,Z7042,Z2692,Z2692⟩,⟨Z3566,Z7682,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7689 u94 94),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),Z4707,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6074,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,Z7057,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R Z7802 u64 64),(R u1 Z186 1)⟩,⟨Z1177,(R Z5304 u124 124),Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z6453 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7238 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z535,Z4239,Z535,Z535⟩,⟨Z1341,(R Z5478 u124 124),Z1341,Z1341⟩,⟨Z2319,(R Z6670 u64 64),Z2319,Z2319⟩,⟨(R (R Z2998 u106 106) u124 124),Z7412,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z718 15),Z4419,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1501 32),Z5810,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6905,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,Z7542,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7714,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z4727 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6150,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2731 53),(R Z7117 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z7845 u64 64),(R Z328 u79 79)⟩,⟨Z1218,Z5326,Z1218,Z1218⟩,⟨(R u42 Z2157 42),(R Z6494 u94 94),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2903,Z7266,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,(R Z5503 u124 124),Z1377,Z1377⟩,⟨(R u38 Z2356 38),(R Z6708 u64 64),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u121 Z3040 121),Z7439,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4619,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1620 32),(R Z5832 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2600,(R Z6936 u94 94),Z2600,Z2600⟩,⟨Z3355,(R Z7578 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R (R (R Z7740 u31 31) u64 64) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1105 86),Z5213,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2007 103),(R Z6258 u31 31),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2750 117),(R Z7151 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5391,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6530 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2928 57),Z7303,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,Z4314,Z619,Z619⟩,⟨(R u32 Z1399 32),(R Z5563 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 Z2433 112),Z6790,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7462,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4642,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨Z2646,Z6978,Z2646,Z2646⟩,⟨Z3422,Z7639,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R Z7771 u31 31),(R u68 Z162 68)⟩,⟨Z1141,Z5280,Z1141,Z1141⟩,⟨(R u103 Z2029 103),Z6334,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2806,(R Z7192 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z4192,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1309,Z5414,Z1309,Z1309⟩,⟨Z2239,(R (R Z6598 u31 31) u64 64),Z2239,Z2239⟩,⟨(R u121 Z2944 121),(R Z7358 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4386,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1447,(R Z5585 u124 124),Z1447,Z1447⟩,⟨(R u112 Z2491 112),(R Z6853 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩,⟨⟨Z945,Z4686,Z945,Z945⟩,⟨Z1799,Z5986,Z1799,Z1799⟩,⟨Z2674,(R (R Z7008 u31 31) u64 64),Z2674,Z2674⟩,⟨Z3517,(R Z7657 u31 31),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R Z7695 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4713,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6088,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2716 u124 124),Z7079,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3792,Z7812,(R u65 Z213 65)⟩,⟨Z1181,Z5309,Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z6462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2869,Z7246,Z2869,Z2869⟩⟩,⟨⟨(R Z544 u79 79),Z4248,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1355,Z5484,Z1355,Z1355⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨(R u57 Z3002 57),(R Z7424 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4598,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5814 u124 124),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6913,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3304 112),Z7552,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7723,(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z4731,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u38 Z1935 38),Z6185,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2736 53),Z7122,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R Z7850 u64 64),(R u4 Z340 4)⟩,⟨Z1235,Z5335,Z1235,Z1235⟩,⟨(R u42 Z2162 42),(R Z6499 u31 31),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2907,(R Z7271 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z581 68),Z4298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1385,(R Z5507 u124 124),Z1385,Z1385⟩,⟨(R u78 Z2384 78),Z6734,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3062,(R Z7443 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z851 65),Z4629,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5836 u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2607,Z6941,Z2607,Z2607⟩,⟨Z3373,(R (R Z7596 u64 64) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3708,(R (R Z7753 u64 64) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1118 86),Z5218,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2012 103),Z6280,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2754 53),(R Z7169 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R Z6538 u94 94),Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R Z7333 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4338,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1407 32),Z5573,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u103 Z2441 103),Z6802,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3179 u64 64),(R Z7473 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z905,Z4646,Z905,Z905⟩,⟨Z1741,(R Z5869 u124 124),Z1741,Z1741⟩,⟨Z2658,(R Z6983 u31 31),Z2658,Z2658⟩,⟨Z3462,(R (R Z7643 u31 31) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R (R Z7775 u31 31) u64 64),(R u68 Z166 68)⟩,⟨Z1157,Z5286,Z1157,Z1157⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6358,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u53 Z2817 53),Z7198,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z4200,Z440,Z440⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R u42 Z2245 42),Z6610,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2948 57),(R Z7366 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4398,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1469 u31 31),Z5792,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 Z2495 112),Z6871,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7511 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z956,Z4691,Z956,Z956⟩,⟨(R u103 Z1808 103),Z6014,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2679,(R Z7026 u64 64),Z2679,Z2679⟩,⟨Z3540,(R Z7666 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7700 u31 31),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4718,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z6100 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z7087,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3806,Z7827,Z228⟩,⟨(R u32 Z1191 32),Z5313,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2140 42),Z6478,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2883 u64 64),(R Z7255 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4255,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1367 u31 31),Z5494,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2342,Z6692,Z2342,Z2342⟩,⟨(R u57 Z3012 57),Z7429,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4602,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1597,Z5824,Z1597,Z1597⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,⟨Z3325,Z7558,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7728,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5199,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u38 Z1945 38),Z6206,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2740 117),Z7126,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),Z5339,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2195,Z6515,Z2195,Z2195⟩,⟨Z2911,Z7283,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z589 68),(R Z4303 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1389,Z5554,Z1389,Z1389⟩,⟨(R u15 Z2414 15),Z6756,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3074 u64 64),(R Z7450 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4633,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u1 Z1666 1),Z5856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6945 u64 64),Z2611,Z2611⟩,⟨Z3382,Z7627,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R (R Z7762 u64 64) u94 94),(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),Z5227,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2021 103),Z6305,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7177,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1290,(R Z5405 u124 124),Z1290,Z1290⟩,⟨Z2228,(R (R Z6568 u64 64) u94 94),Z2228,Z2228⟩,⟨(R u121 Z2936 121),Z7340,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4354,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1422,Z5577,Z1422,Z1422⟩,⟨(R u112 Z2483 112),Z6823,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3183,Z7480,Z3183,Z3183⟩⟩,⟨⟨Z922,Z4674,Z922,Z922⟩,⟨(R (R Z1764 u102 102) u106 106),Z5954,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2662,(R Z6991 u64 64),Z2662,Z2662⟩,⟨Z3491,(R Z7647 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,(R Z7788 u31 31),(R u68 Z170 68)⟩,⟨Z1162,Z5290,Z1162,Z1162⟩,⟨(R u112 Z2073 112),(R Z6398 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2834 117),Z7224,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4222,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1330,Z5427,Z1330,Z1330⟩,⟨(R Z2267 u48 48),(R Z6626 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7388,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4409 u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1473 u31 31),Z5802,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2499 112),Z6884,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3246,Z7517,Z3246,Z3246⟩⟩,⟨⟨Z966,Z4696,Z966,Z966⟩,⟨(R u4 Z1825 4),Z6030,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R Z7035 u64 64),Z2684,Z2684⟩,⟨Z3550,Z7678,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z7707,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4723 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z7107,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z3828,(R Z7839 u64 64),Z281⟩,⟨(R u86 Z1209 86),Z5322,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u42 Z2147 42),Z6482,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2896,(R Z7260 u31 31),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z560 4),Z4278,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨Z2347,(R Z6698 u64 64),Z2347,Z2347⟩,⟨(R u121 Z3036 121),(R Z7434 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z811,(R Z4612 u124 124),Z811,Z811⟩,⟨(R (R Z1603 u79 79) u96 96),Z5828,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2582,Z6929,Z2582,Z2582⟩,⟨Z3341,Z7567,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R (R Z7733 u31 31) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5205 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1949 38),Z6226,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2744 117),(R (R Z7136 u64 64) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),Z5386,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,Z6520,Z2210,Z2210⟩,⟨(R u57 Z2920 57),(R Z7291 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4309,Z599,Z599⟩,⟨Z1393,Z5558,Z1393,Z1393⟩,⟨(R u112 Z2428 112),Z6782,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7456 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z890 u22 22),(R Z4638 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1698 65),(R Z5861 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6972 u94 94),Z2634,Z2634⟩,⟨Z3415,(R Z7633 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R Z7766 u94 94),(R u4 Z157 4)⟩,⟨Z1129,(R Z5232 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2025 103),(R Z6314 u31 31),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7185,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R Z5409 u124 124),Z1299,Z1299⟩,⟨Z2235,(R Z6589 u31 31),Z2235,Z2235⟩,⟨(R u121 Z2940 121),Z7348,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4360 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5581 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2487 112),Z6834,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3206 u94 94),(R Z7485 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z940,(R Z4681 u124 124),Z940,Z940⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨Z2667,(R Z6999 u94 94),Z2667,Z2667⟩,⟨Z3500,(R (R Z7651 u64 64) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3778,(R (R Z7793 u31 31) u64 64),(R u68 Z174 68)⟩,⟨Z1167,(R Z5300 u124 124),Z1167,Z1167⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6442,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7229 u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4234,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1337 u94 94),Z5473,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7394 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4414,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1496 u94 94),Z5806,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2503 112),Z6898,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3258,(R (R Z7530 u64 64) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z970,Z4701,Z970,Z970⟩,⟨(R u4 Z1833 4),Z6054,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R Z7044 u31 31),Z2693,Z2693⟩,⟨Z3568,(R Z7684 u64 64),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R Z7692 u94 94),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6078,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2713 u124 124),Z7070,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,Z7805,(R u65 Z202 65)⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6454 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,(R Z7239 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R Z540 u79 79),Z4240,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1343,Z5479,Z1343,Z1343⟩,⟨Z2320,Z6674,Z2320,Z2320⟩,⟨Z2999,Z7419,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z720 15),Z4420,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1504 32),(R Z5811 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6906,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3292,Z7543,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z7718,(R u65 Z28 65)⟩,⟨Z1023,(R Z4728 u124 124),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6154,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R Z7118 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3835,(R Z7847 u64 64),Z334⟩,⟨(R u86 Z1221 86),Z5331,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u42 Z2159 42),(R Z6495 u94 94),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2904,Z7267,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z574 68),Z4293,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,Z5504,Z1379,Z1379⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z6710 u64 64),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u121 Z3041 121),Z7440,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4620,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1623 32),Z5833,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2601,(R Z6937 u31 31),Z2601,Z2601⟩,⟨Z3357,Z7580,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R Z7744 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1108 86),Z5214,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2008 103),(R Z6260 u31 31),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2751 117),(R Z7162 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z6531 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4316,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1400 32),Z5564,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6795,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7464,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z899,Z4643,Z899,Z899⟩,⟨(R u42 (R u38 Z1717 38) 42),(R Z5866 u124 124),(R u42 (R u38 Z1717 38) 42),(R u42 (R u38 Z1717 38) 42)⟩,⟨Z2647,Z6979,Z2647,Z2647⟩,⟨Z3424,Z7640,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R Z7772 u31 31),(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),Z5281,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2030,Z6336,Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R Z7193 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4194,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R Z5415 u124 124),Z1310,Z1310⟩,⟨Z2240,(R (R Z6600 u31 31) u64 64),Z2240,Z2240⟩,⟨(R u121 Z2945 121),(R (R Z7361 u64 64) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4388,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1452,Z5586,Z1452,Z1452⟩,⟨(R u112 Z2492 112),(R (R Z6855 u31 31) u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R Z3232 u64 64),(R Z7500 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z948,Z4688,Z948,Z948⟩,⟨(R u103 Z1802 103),Z5998,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2675,(R Z7015 u64 64),Z2675,Z2675⟩,⟨Z3536,(R (R Z7659 u31 31) u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R (R Z7696 u64 64) u94 94),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4714,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z6090,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2717 u124 124),(R Z7081 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R Z7814 u64 64),(R u65 Z214 65)⟩,⟨Z1182,(R Z5310 u124 124),Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z6470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,(R Z7247 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z545 u79 79),Z4250,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1363 u31 31),(R Z5485 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2325,(R Z6685 u64 64),Z2325,Z2325⟩,⟨(R u57 Z3003 57),(R Z7425 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4599,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1590,(R Z5815 u124 124),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6914,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7553,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7725,(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z4732,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u38 Z1937 38),Z6186,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2737 117),Z7123,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R Z7851 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z5336,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨Z2908,(R Z7277 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z583 68),Z4300,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1386,Z5508,Z1386,Z1386⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6737,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3068,(R (R Z7444 u31 31) u94 94),Z3068,Z3068⟩⟩,⟨⟨Z859,Z4630,Z859,Z859⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5837,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2608,Z6942,Z2608,Z2608⟩,⟨Z3375,(R Z7602 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,(R Z7756 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5219 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2014 103),(R Z6292 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2755 53),(R Z7172 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5396,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z6550 u94 94),Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R Z7334 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4339,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1412 32),(R Z5574 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u103 Z2444 103),Z6803,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3180 u64 64),Z7475,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4647,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5870 u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2659,Z6988,Z2659,Z2659⟩,⟨Z3465,(R Z7644 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R Z7784 u31 31),(R u68 Z167 68)⟩,⟨Z1158,Z5287,Z1158,Z1158⟩,⟨(R u103 Z2062 103),(R Z6362 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2819 53),Z7199,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u42 Z456 42),Z4218,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1317,Z5423,Z1317,Z1317⟩,⟨Z2252,Z6614,Z2252,Z2252⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7367 u31 31),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4400,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1470 u31 31),(R Z5793 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2496 112),(R Z6873 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R Z3237 u31 31),(R Z7513 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z958,Z4692,Z958,Z958⟩,⟨Z1815,Z6018,Z1815,Z1815⟩,⟨Z2680,(R Z7030 u64 64),Z2680,Z2680⟩,⟨Z3543,(R Z7672 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7701 u31 31),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4720,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z6102,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z7089,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3823,(R Z7829 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),Z5318,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2141 42),Z6479,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2890,(R (R Z7256 u64 64) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z554 4),Z4256,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1368,Z5495,Z1368,Z1368⟩,⟨Z2344,Z6694,Z2344,Z2344⟩,⟨(R u57 Z3013 57),Z7430,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4604,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5825 u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2573,Z6921,Z2573,Z2573⟩,⟨Z3331,Z7561,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,(R Z7729 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5200,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u38 Z1946 38),Z6214,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2741 117),(R Z7127 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6517,Z2196,Z2196⟩,⟨(R u57 Z2914 57),(R Z7286 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4304 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1390,Z5555,Z1390,Z1390⟩,⟨(R u15 Z2417 15),Z6758,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3075 u64 64),(R Z7451 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4635,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1689 65),Z5858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6958 u64 64),Z2613,Z2613⟩,⟨Z3384,(R Z7629 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R Z7763 u94 94),(R u4 Z154 4)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5229,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2022 103),Z6306,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z7178 u94 94),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3883,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1291,Z5406,Z1291,Z1291⟩,⟨Z2230,(R Z6570 u31 31),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R Z7342 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4356,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,(R Z5578 u124 124),Z1423,Z1423⟩,⟨(R u112 Z2484 112),(R Z6828 u64 64),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3184 u64 64),(R Z7482 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z928,Z4676,Z928,Z928⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2663,(R (R Z6992 u31 31) u94 94),Z2663,Z2663⟩,⟨Z3493,(R Z7648 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,(R (R Z7790 u31 31) u64 64),(R u68 Z171 68)⟩,⟨Z1163,Z5291,Z1163,Z1163⟩,⟨(R u112 Z2076 112),(R Z6410 u94 94),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7226 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4223,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1334,(R Z5428 u124 124),Z1334,Z1334⟩,⟨(R u112 Z2273 112),Z6634,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z2953 57),(R Z7391 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4410 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1485,Z5803,Z1485,Z1485⟩,⟨(R u112 Z2500 112),Z6886,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3247,Z7518,Z3247,Z3247⟩⟩,⟨⟨Z967,(R Z4697 u124 124),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6034,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,(R Z7036 u64 64),Z2690,Z2690⟩,⟨Z3563,Z7679,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,Z7708,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4724 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6130 u94 94),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2727 53),(R Z7108 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3829,(R Z7841 u64 64),(R u15 Z295 15)⟩,⟨(R u86 Z1211 86),Z5323,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u42 Z2149 42),(R Z6490 u64 64),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2898,(R Z7261 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z561 4),Z4280,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,Z5499,Z1374,Z1374⟩,⟨Z2348,(R Z6700 u64 64),Z2348,Z2348⟩,⟨(R u121 Z3037 121),(R Z7435 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5829 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2585,(R Z6931 u64 64),Z2585,Z2585⟩,⟨Z3351,(R Z7568 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R Z7736 u31 31) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5206,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1950 38),Z6245,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2745 117),(R Z7142 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R Z5387 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6521,Z2212,Z2212⟩,⟨(R u57 Z2921 57),(R Z7292 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4310,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1394,Z5560,Z1394,Z1394⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6785,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7457 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u86 Z891 86),(R Z4639 u124 124),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6973 u31 31),Z2635,Z2635⟩,⟨Z3417,(R Z7634 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R (R Z7767 u64 64) u94 94),(R u4 Z158 4)⟩,⟨Z1130,Z5233,Z1130,Z1130⟩,⟨(R u103 Z2026 103),(R Z6316 u31 31),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2784 117),(R Z7187 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3954,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5410,Z1300,Z1300⟩,⟨Z2236,(R Z6590 u31 31),Z2236,Z2236⟩,⟨(R u121 Z2941 121),Z7349,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4362,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1444 u124 124),Z5582,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2488 112),Z6835,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3207 u94 94),Z7486,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z941,(R Z4682 u124 124),Z941,Z941⟩,⟨(R Z1790 u39 39),Z5978,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,(R (R Z7000 u64 64) u94 94),Z2668,Z2668⟩,⟨Z3503,(R Z7654 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3780,(R (R Z7795 u31 31) u64 64),(R u1 Z176 1)⟩,⟨Z1169,Z5301,Z1169,Z1169⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6446 u64 64),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2845 117),Z7234,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,Z4236,Z517,Z517⟩,⟨Z1338,Z5475,Z1338,Z1338⟩,⟨Z2299,Z6654,Z2299,Z2299⟩,⟨(R u121 Z2977 121),(R Z7396 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4416,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1497 u94 94),Z5807,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2504 112),(R Z6900 u64 64),(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3259,(R (R Z7538 u31 31) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6058,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z7048,Z2698,Z2698⟩,⟨Z3570,(R Z7686 u64 64),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40043 ok40043)
