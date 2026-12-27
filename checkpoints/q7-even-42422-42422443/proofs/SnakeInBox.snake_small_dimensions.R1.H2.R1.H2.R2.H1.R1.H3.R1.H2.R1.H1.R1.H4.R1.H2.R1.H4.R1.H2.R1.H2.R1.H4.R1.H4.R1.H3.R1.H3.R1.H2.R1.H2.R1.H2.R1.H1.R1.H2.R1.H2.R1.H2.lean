import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244349) (lf 8560289163674697580624) (lf 90117)) (node (lf 88859811120685952419553286) (lf 98967589650476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 1022424876948422668) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404841) (lf 7674584207470803320854) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 119852807864366) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698504331) (lf 1022420480646676518) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 1153040262198132762) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 131950321729582) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 9371981916323250487348) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 828750301762093068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 140752387833950) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 125353251864654) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 9372081008709192351820) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087639) (lf 7674674275065304383502) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 7896125292435443646508) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 1022420479438716948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 7969840199041750106134) (lf 614443) (lf 614443))) (node (node (lf 42334217674763) (lf 3359103) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288719401) (lf 1080983764853276718) (lf 3288719401) (lf 3288719401)) (node (lf 14027432077) (lf 1022420481854636088) (lf 14027432077) (lf 14027432077)) (node (lf 132506789224625) (lf 882796797167697958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691192343) (lf 1026919680013271092) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 1153018271025725452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338057388088) (lf 7674728330355460833316) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 4228079639) (lf 15436128358) (lf 4228079639) (lf 4228079639)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520355442768) (lf 1153035863346249742) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178773) (lf 8191291218610912624696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 1044959918186889238) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389533805) (lf 1153043560464629782) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 918828890909671468) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 9371765743541136310324) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 1022425980218163268) (lf 5436465225) (lf 5436465225)) (node (lf 811059) (lf 972878685319921720) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1080963975053443126) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 1135009369000886330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564262040) (lf 6936651389728249266190) (lf 14564262040) (lf 14564262040)) (node (lf 17249050869) (lf 8191201136722760400934) (lf 17249050869) (lf 17249050869))) (node (node (lf 3422855203) (lf 1035947770123173978) (lf 3422855203) (lf 3422855203)) (node (lf 516155) (lf 139653412798566) (lf 516155) (lf 516155)) (node (lf 134705543946405) (lf 1044923084413141012) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 1153035866433257532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 918834384642424878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 124809066578008) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 6936804518712649908250) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 112159112134702) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 140752723837016) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1044939577892864062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3959644171) (lf 112159246368844) (lf 3959644171) (lf 3959644171)) (node (lf 101717040857240) (lf 1026932871938031692) (lf 101717040857240) (lf 101717040857240)) (node (lf 1794253) (lf 999887087736700942) (lf 1794253) (lf 1794253)) (node (lf 140204310257855) (lf 7969840213335401267248) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125906229436579) (lf 1144046255673950320) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 9371981942711529554020) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 7969687076654419230742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 8560226106682844512324) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 1153049062452035672) (lf 155659)) (node (lf 127005875298467) (lf 9297969755648862617644) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 124805308334094) (lf 13624729795) (lf 13624729795)) (node (lf 8855486620552901755048) (lf 6789194535126662774806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 61026184060967) (lf 138546787237934) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 1022431475763118118) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312604388730732592) (lf 828752502127525924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 139646903238702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 9297996782744185028662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 891800696545394700) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 6936768495413189017636) (lf 7986798647) (lf 7986798647))) (node (node (lf 1548443) (lf 131950455947342) (lf 1548443) (lf 1548443)) (node (lf 9224218816401005428890) (lf 16107044942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 7969840194643703595022) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 7010609525898806263864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 963864884029276204) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 140752723279892) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 7674701301061115166742) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1080989262411497518) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139599) (lf 1044959920468590648) (lf 44535523139599) (lf 44535523139599)) (node (lf 8892402629997261095088) (lf 140748629737510) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 8855464076158700388406) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 1153025967607234572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 1153035864822644772) (lf 1007707) (lf 1007707))) (node (node (lf 6375858203) (lf 16912449541) (lf 6375858203) (lf 6375858203)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1153043559927758862) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 1153043562746331192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 9298194935630231552044) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 124805576917028) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 846764701211131930) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597698182) (lf 1026915281966759980) (lf 9597698182) (lf 9597698182)) (node (lf 3959840803) (lf 8412553066105004310580) (lf 3959840803) (lf 3959840803)) (node (lf 7583965257) (lf 1044959921273897028) (lf 7583965257) (lf 7583965257)) (node (lf 2056437) (lf 855787294031331388) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 1144014369970962486) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (node (lf 12765696389844702937114) (lf 1153003977508569102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 1153030367398641702) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 11476983971) (lf 11476983971)) (node (lf 8523341879) (lf 8855419057754612645974) (lf 8523341879) (lf 8523341879)) (node (lf 9003056068993060733092) (lf 1153022669609173012) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 1153043563014766652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 1135007169977434158) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 1022408385884373028) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 7674692296060883664922) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 376837) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 131953475846196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 720654015100207116) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 1044942876427747396) (lf 958517) (lf 958517))) (node (node (lf 12550627475) (lf 13691314252) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6789140487533087719438) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 7674701315354766327856) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 918828887084220460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 9298240003512342544486) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 792721505414152214) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 7969930297422576746566) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 9371765739143089799212) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1613893) (lf 1022431474152505358) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 6936804516513626652694) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 15301640238) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124497688531386380) (lf 1022421580829409328) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363505) (lf 936838893184614436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182836929063844724740) (lf 837768495663366196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 9298077847537477845046) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 140748226920460) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894349) (lf 139647037456462) (lf 12684894349) (lf 12684894349)) (node (lf 4094124077) (lf 1135024762163740750) (lf 4094124077) (lf 4094124077)) (node (lf 14967062742) (lf 7674701296663068655630) (lf 14967062742) (lf 14967062742)) (node (lf 3326217) (lf 8191201146618365050936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 119858310889516) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 1022413882503069718) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 8191246163922941165590) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 9060335621) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833321) (lf 1135039055815114798) (lf 132503030833321) (lf 132503030833321)) (node (lf 43435743043599) (lf 1022431477239513148) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 936845490254381104) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 837769595174993974) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 1153040261258608652) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 8560081975002093977638) (lf 2056411) (lf 2056411))) (node (node (lf 6375858191) (lf 17046683653) (lf 6375858191) (lf 6375858191)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 747685509006147604) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1153025970828460092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 9372080991117006307372) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 124806919094328) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 999887088542007322) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1022439174492110918) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 999902482107449404) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (node (lf 466999) (lf 139650460008506) (lf 466999) (lf 466999)) (node (lf 14967070923) (lf 1153006176531857422) (lf 14967070923) (lf 14967070923)) (node (lf 14093884496544365527102) (lf 6936804530807277813808) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894308389) (lf 1144039658604183652) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341815) (lf 8855473100950141190230) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798918) (lf 7674728321559367811092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 7969930293024530235454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3285391) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 1144016568389681198) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1022424878559035428) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7674701303260138422298) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 119855693643822) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 9298122882434240004148) (lf 101716973740181) (lf 101716973740181)) (node (lf 981902380672499858) (lf 8191020978444014092300) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 972891879459455056) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698373275) (lf 1135019264605519879) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 131955086458956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1153012773601722382) (lf 778331) (lf 778331)) (node (lf 141304291885296) (lf 1153029268558086192) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8412526040113757855876) (lf 981879282806931500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228358193) (lf 124807724097604) (lf 4228358193) (lf 4228358193)) (node (lf 7047274569) (lf 882793497961725974) (lf 7047274569) (lf 7047274569)) (node (lf 3424567) (lf 8191327255104513048646) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 7896044227642150830124) (lf 3288670247) (lf 3288670247)) (node (lf 11953940559313576148996) (lf 124805308383252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 1153022669743390742) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 17046683694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 1022435874480783408) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347121) (lf 792724804620124198) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147925139) (lf 12080685108) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 125356540198966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 8191102043237306908684) (lf 135804653068487) (lf 135804653068487)) (node (lf 7047159865) (lf 7969840206738331500580) (lf 7047159865) (lf 7047159865))) (node (node (lf 1548437) (lf 15301910628) (lf 1548437) (lf 1548437)) (node (lf 68723570860077) (lf 1144034160575987790) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376071249) (lf 1153029266276384782) (lf 6376071249) (lf 6376071249)) (node (lf 3260685) (lf 8191210153817619808312) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 138550008840236) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 1022425977131155478) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 1153035863883120662) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 810742499852582956) (lf 1171471) (lf 1171471)) (node (lf 131953275011216) (lf 100067638165556) (lf 131953275011216) (lf 131953275011216)) (node (lf 100949364644899552838074382) (lf 1022424880303865918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 846777895753318456) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 963870384875814966) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 9371864826031473524794) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311374549144) (lf 8191020979543525720078) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 7674674288259443916838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 1035945571099918422) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 138553766936676) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076771388835266596) (lf 855771900063236116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 7969885255928744820796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335889) (lf 3424613) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1080962874132037678) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 138001461280830) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 6789194537325686030362) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 98965106622510) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 12080234548) (lf 12550824099) (lf 12550824099)) (node (lf 131955422757008) (lf 1022435876628267088) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056403) (lf 891817190561988670) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 1135009369605242938) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974313) (lf 9298185936127558189114) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698504347) (lf 846764700405825550) (lf 14698504347) (lf 14698504347)) (node (lf 141304358887647) (lf 8560118009296671146032) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414891845003001860) (lf 1135033558995271782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 9298239996915272777818) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 1153040261795479572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457325) (lf 1153043563148984382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3457393) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1135019264605519918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 140752723410980) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 7969930273233320935450) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 125351036829703) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8486529193584326639668) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 720660612170072076) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040503) (lf 999917875270238296) (lf 1040503) (lf 1040503))) (node (node (lf 10805797013) (lf 638983) (lf 10805797013) (lf 10805797013)) (node (lf 103916399583387) (lf 8486529206778466173004) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604047) (lf 7674638246268285353998) (lf 8523604047) (lf 8523604047)) (node (lf 17249042672) (lf 8560226095687728234544) (lf 17249042672) (lf 17249042672))) (node (node (lf 56628003266595) (lf 1144008871808188460) (lf 56628003266595) (lf 56628003266595)) (node (lf 175926021685304) (lf 124805308317708) (lf 175926021685304) (lf 175926021685304)) (node (lf 7047258153) (lf 999887088273571862) (lf 7047258153) (lf 7047258153)) (node (lf 3440955) (lf 1153049061244076102) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 1153043564356943952) (lf 90119)) (node (lf 100616656707747) (lf 7896017206044386557996) (lf 100616656707747) (lf 100616656707747)) (node (lf 13356277955) (lf 1022431474018287628) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388489) (lf 6789149499130388987926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 34637904994347) (lf 125351037091886) (lf 34637904994347) (lf 34637904994347)) (node (lf 981896882577490058) (lf 1022421580158320678) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510992464) (lf 1153043560733065242) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 131950455947310) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 9372026952319524274228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110882003) (lf 846764700271607820) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 140753058922600) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845205) (lf 126452897726542) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 14362001486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 8191183109130111352846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 8560289146082511536176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 8855355984270085161004) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1022424877485293588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 8191201127926667378710) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 1135026961187029038) (lf 3288719377) (lf 3288719377)) (node (lf 13758931085) (lf 1022421581366280248) (lf 13758931085) (lf 13758931085)) (node (lf 141303419117745) (lf 936839992696242214) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5838675991) (lf 1026919680147488820) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 8043744286519220420662) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 7969840193544191967244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693417238545760312) (lf 1153030367264423972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6375563287) (lf 15436144742) (lf 6375563287) (lf 6375563287)) (node (lf 11658900734477227950124) (lf 126458199326806) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 23623041104) (lf 8191327224318187470862) (lf 23623041104) (lf 23623041104)) (node (lf 3195157) (lf 1153035866164822072) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 8855419034664868462636) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 140752723296278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 738678310154043418) (lf 7584194637) (lf 7584194637))) (node (node (lf 79174434898054) (lf 11543085061) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959857203) (lf 837768491972378676) (lf 3959857203) (lf 3959857203)) (node (lf 7583965263) (lf 1022431477776384068) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 999900283084193848) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1135007170581987382) (lf 5972893717) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 1144016568389845050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 7674521152677973508110) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 1153024869840420902) (lf 17249050861) (lf 17249050861))) (node (node (lf 11208532131) (lf 1080983766262743130) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 138554572243056) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229124) (lf 140748226986004) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 8191327249606954909756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 100060793061422) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 124809469231198) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 7010591495007622332442) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 8926117934) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 140752723886174) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 140750240350270) (lf 2007157) (lf 2007157))) (node (node (lf 6107127819) (lf 13690830853) (lf 6107127819) (lf 6107127819)) (node (lf 833265998702641304) (lf 1035940071326990412) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2072795) (lf 1044923084010487822) (lf 2072795) (lf 2072795)) (node (lf 140203773386943) (lf 8191201142220318539824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413531813) (lf 1144052852743716988) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 9298240002412830916708) (lf 140200551866551) (lf 140200551866551)) (node (lf 8781695141208057757862) (lf 1153006177068728342) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506479) (lf 1153035866970128452) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 1153049062854688862) (lf 548875)) (node (lf 819747502366670982) (lf 9371756731943835041836) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14161600707) (lf 1022421578547707918) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 6936768487716607623190) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 139646433083438) (lf 34637904994319) (lf 34637904994319)) (node (lf 42336231399437) (lf 1044959919260631078) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 846766900637040676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 139647037456430) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9371783759039157452854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 936836692819181580) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 7674638258362913259556) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747853) (lf 138547391594574) (lf 10805747853) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 16912449614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604055) (lf 8191201123528620867598) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 7305757431078695960632) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1080958476085739564) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 124805308399638) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 7969849206241004863510) (lf 1941675) (lf 1941675))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 1135032458745249838) (lf 7583703085) (lf 7583703085)) (node (lf 52232238784583) (lf 140752723574840) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107209818288) (lf 828759099197292592) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782161559) (lf 1135006071204577332) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8191291194421656813580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 1153040262869221412) (lf 1007675) (lf 1007675))) (node (node (lf 4228046863) (lf 16912523388) (lf 4228046863) (lf 4228046863)) (node (lf 12685107373) (lf 125358956118106) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 1153049057485979662) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 1153049060304551992) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 9371981911925203976236) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 124805711134758) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 855771900465889306) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 9297996781644673400884) (lf 12282405043) (lf 12282405043)) (node (lf 7583965201) (lf 140752723673156) (lf 7583965201) (lf 7583965201)) (node (lf 2007267) (lf 891816091050360892) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 102263507501114) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 126456320278586) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 720660612304289806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529118) (lf 8191291208715307974694) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013854883) (lf 1080989263820882020) (lf 12013854883) (lf 12013854883)) (node (lf 516143) (lf 9371927891819419615318) (lf 516143) (lf 516143)) (node (lf 9003074083391570215076) (lf 8191201126827155750932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 1153049060572987452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 1144014369366392878) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1022413883442593828) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 7969840201240773361690) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 1089582) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 138550545711156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 1152999579327774732) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 140750643003460) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 1080976069681348684) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 119860458373196) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 7674584203072756809742) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 7969849220534656024624) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412490009117514285188) (lf 94563234857004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17047216314) (lf 9372026979807314968678) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243941) (lf 828750302433181718) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 8191291226307494019142) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 7527109346167288709164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505150531) (lf 140752723230734) (lf 55530505150531) (lf 55530505150531)) (node (lf 893027) (lf 7010591492808599076886) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 15435874350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 1022424879364341808) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 972867690203643940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243022085866012676) (lf 918833288956182580) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638441930775) (lf 1135007169977630774) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 7969732107153134878732) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 1153018272636338212) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319053) (lf 14362402902) (lf 1319053) (lf 1319053)) (node (lf 8389107771) (lf 1144031961552699470) (lf 8389107771) (lf 8389107771)) (node (lf 139652943790294) (lf 7969849201842958352398) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178765) (lf 1153024871048380472) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1022418280549646358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 1153030366324899862) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 1089543) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 1144046255204073518) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232104501263) (lf 1044959920737026108) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 972874287273410608) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 100064618463286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 9372080996614564446262) (lf 100617327796375) (lf 100617327796375)) (node (lf 729161) (lf 1153043559793541132) (lf 729161) (lf 729161)) (node (lf 2056379) (lf 1153018272770555942) (lf 2056379) (lf 2056379))) (node (node (lf 1288081174635429910) (lf 17046683655) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 139100905971885) (lf 139652607492186) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 792721505279934484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 8191237177614407335996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 837764100167843978) (lf 98961281417262) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047028805) (lf 124807187529788) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 1044923084815794202) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8412634130898297126964) (lf 12550856883) (lf 12550856883)) (node (lf 131955422757064) (lf 1044959921408114758) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023635) (lf 1044938478381236284) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 12482723847) (lf 14563877013) (lf 14563877013)) (node (lf 466997) (lf 9298122885732774887482) (lf 466997) (lf 466997)) (node (lf 14967070875) (lf 747685508603494414) (lf 14967070875) (lf 14967070875)) (node (lf 115457101795695841518534718) (lf 7010591507102250238000) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 9298194958719975735382) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 1153030366190682132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 1153035866567475262) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3375473) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 112155421147182) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1022425978070679588) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 7969849208440028119066) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 119855827861550) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 8855419039062914973748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1153002877862707212) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 999913477223727184) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073868947) (lf 1144026464464650316) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 138552156323916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376054863) (lf 6789194530728616263694) (lf 6376054863) (lf 6376054863)) (node (lf 17249059068) (lf 8191246178216592326704) (lf 17249059068) (lf 17249059068))) (node (node (lf 1368103) (lf 1035922479140683820) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 1022395190134030348) (lf 4228325425) (lf 4228325425)) (node (lf 7047274537) (lf 891800697216483350) (lf 7047274537) (lf 7047274537)) (node (lf 3473719) (lf 8560262136579375169606) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 9297996777246626889772) (lf 3825541159) (lf 3825541159)) (node (lf 11953940561512800755716) (lf 1022407285298987028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 7010609507207108591638) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 981902372551442478) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 1044959919931719728) (lf 13758980237) (lf 13758980237)) (node (lf 132507057660081) (lf 828753601639153702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 12080021511) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 126456051843126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 7969786150348663422988) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338862825560) (lf 8191201135623248773156) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1548429) (lf 15301640199) (lf 1548429) (lf 1548429)) (node (lf 4094074925) (lf 1135039055815114830) (lf 4094074925) (lf 4094074925)) (node (lf 193520355442768) (lf 1153030365788028942) (lf 193520355442768) (lf 193520355442768)) (node (lf 3293453) (lf 1153025970560024632) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 139649520484396) (lf 15637815465) (lf 15637815465)) (node (lf 963880284776317062) (lf 1022431474689376278) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 8191327228716233981974) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3154255887) (lf 810742499986800684) (lf 3154255887) (lf 3154255887)) (node (lf 131953274978448) (lf 7896026217641687826484) (lf 131953274978448) (lf 131953274978448)) (node (lf 1712209) (lf 936853182742134846) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 855785095008075832) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1026920779524898870) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 12482887738) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376728) (lf 1153002877996924942) (lf 14564376728) (lf 14564376728)) (node (lf 1711436586065756220) (lf 7969822193439333613606) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1335331) (lf 1080981567373705302) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 936836693356052500) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359007) (lf 8191246184813662093372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598033) (lf 3457381) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1135006070465789998) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 124807724400708) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 6936768489915630878746) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 100064484048942) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 963869282075787316) (lf 12550824083) (lf 12550824083)) (node (lf 131955422724240) (lf 1044959922079203408) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 936853186835775550) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 1144016568860000314) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 9372026955618059157562) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 855771899660582926) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358887615) (lf 1153022671488221232) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517145063587) (lf 1144040758115811430) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228309039) (lf 9372026973210245202010) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 1153043560330412052) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 1153049060707205182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 1144026463994478638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 1022413883576811558) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 8191291202118238208026) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 125353386082350) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8855464075059188760628) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 738678309214519308) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 1044953871544025176) (lf 974951) (lf 974951))) (node (node (lf 10805797005) (lf 1105998) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 8855464088253328293964) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 8191147080333092323342) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1153035865627951152) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 6862999537914772619308) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926021685296) (lf 1022407284762116108) (lf 175926021685296) (lf 175926021685296)) (node (lf 108807456308923179341512744) (lf 1044923084547358742) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 8191327260602071187536) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3309885) (lf 1153049061915164752) (lf 155655)) (node (lf 127004935774371) (lf 8043591158634331406380) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461640) (lf 7674593214670058078230) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 126450682937390) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 1022424878693253158) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 747687708834709540) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 138547391594542) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 9372080995515052818484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 855771899526365196) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 7674593222366639472676) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269909) (lf 131948912164869) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029082) (lf 14630469710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087631) (lf 1153022669206519822) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 1153043562209460272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9371864818334892130348) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 1022431474555158548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 8560136009401529499670) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 1144034160575987758) (lf 7583703087) (lf 7583703087)) (node (lf 15906480269) (lf 1022424879901212728) (lf 15906480269) (lf 15906480269)) (node (lf 9445818464107210014928) (lf 999890387479543846) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659603) (lf 1035926879402246196) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091751) (lf 9298122883533751631926) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 8191201122429109239820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 8191291207615796346916) (lf 1024123) (lf 1024123))) (node (node (lf 4228079631) (lf 16107217008) (lf 4228079631) (lf 4228079631)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 1153040261392826382) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 8191327247407931654200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 9298140892434703007788) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 124805308432410) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 792721505682587674) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 11543814188) (lf 79174434898054) (lf 79174434898054)) (node (lf 3557187603) (lf 102266661453876) (lf 3557187603) (lf 3557187603)) (node (lf 7583965261) (lf 1022435875822960708) (lf 7583965261) (lf 7583965261)) (node (lf 111830139851395718072385586) (lf 1044936279357980728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 1135007170716205110) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 117660227125306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 7969669057857863204878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249050813) (lf 7674701309857208188966) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476967587) (lf 1080983766396960858) (lf 11476967587) (lf 11476967587)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041039229092) (lf 7674638249566820237332) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 1153040264479834172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3539303) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 12214255662) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 127558583844968) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 8191183115727181119514) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 5234868231) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586579) (lf 140754334498910) (lf 6107586579) (lf 6107586579)) (node (lf 1024117) (lf 936856485370658884) (lf 1024117) (lf 1024117))) (node (node (lf 6107389979) (lf 13691297868) (lf 6107389979) (lf 6107389979)) (node (lf 101717040758936) (lf 1135019264605536332) (lf 101717040758936) (lf 101717040758936)) (node (lf 2072781) (lf 140748226936846) (lf 2072781) (lf 2072781)) (node (lf 9445881521099734106334) (lf 8560136023695180660784) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692598437) (lf 1144052852877934716) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819316918) (lf 9372026978707803340900) (lf 12819316918) (lf 12819316918)) (node (lf 9076843046387410583718) (lf 738678309885607958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522863) (lf 8560262135479863541828) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 100067101294636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14161633475) (lf 1022424877082640398) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110232232) (lf 7674638250666331865110) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 14362001454) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 140752723427366) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 855774099891798052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182836929063844724740) (lf 819754097153851444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 999887087602483212) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 7969786163542802956324) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894357) (lf 138547525812302) (lf 12684894357) (lf 12684894357)) (node (lf 1548349) (lf 17046683726) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 8560136005003482988558) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 7674692312553558081592) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1135001672419491884) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 1022407285433204758) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 8191210135125922136086) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 1144039658134208558) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 1022421581634715708) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 846773497706807344) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782145171) (lf 1144013270325116980) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 9371981917422762115126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1153035863212032012) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 6789194543922755797030) (lf 2072827) (lf 2072827))) (node (node (lf 6375530511) (lf 16912449543) (lf 6375530511) (lf 6375530511)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 720658413683654676) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 7969849227131725791292) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 9298239971626505338924) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 124806382223408) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 936836693758705690) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 1080958477495304236) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1022431477910601798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 936852087324147772) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 102263641718842) (lf 14563877015) (lf 14563877015)) (node (lf 3825655861) (lf 131953878499386) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825607806998102042) (lf 7674539167076483022862) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 8560226090190170095654) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 8486529212276024311894) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1153024868632461332) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1153029269497610302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 12482723886) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 1022418281489170468) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 8191201130125690634266) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 376839) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447603) (lf 139650057355316) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569923) (lf 720657313635139596) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 999907979665588294) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 1080976069815566412) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 125358016593996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087631) (lf 1153011674090078222) (lf 6376087631) (lf 6376087631)) (node (lf 9408965512754617893054) (lf 1153025970023153712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 11543101484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17047216310) (lf 9372081023002843512934) (lf 17047216310) (lf 17047216310)) (node (lf 7047274597) (lf 846764700942696470) (lf 7047274597) (lf 7047274597)) (node (lf 3359031) (lf 8560226107782356140102) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 837764093925867564) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 140754333843470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893003) (lf 7674674279463350894614) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 16107044910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432139) (lf 1022425978875985968) (lf 14027432139) (lf 14027432139)) (node (lf 141303419347177) (lf 999889287967916068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022086067363844) (lf 98964972617780) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 8191093036038052151308) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 8560118002699601379364) (lf 16577781943) (lf 16577781943))) (node (node (lf 1548449) (lf 14630821978) (lf 1548449) (lf 1548449)) (node (lf 33539064504365) (lf 1080983764853276750) (lf 33539064504365) (lf 33539064504365)) (node (lf 17047478490) (lf 8191210130727875624974) (lf 17047478490) (lf 17047478490)) (node (lf 3195149) (lf 7674701319752812838968) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 126455380754476) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 1022420479572934678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 7969930271034297679894) (lf 1859755) (lf 1859755))) (node (node (lf 13758734477) (lf 94566925844524) (lf 13758734477) (lf 13758734477)) (node (lf 97318323159184) (lf 1144052852273938478) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 140752723607612) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 999895885037682736) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 12214902838) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 918836583800078394) (lf 105015642742935) (lf 105015642742935)) (node (lf 729113) (lf 720657313769357326) (lf 729113) (lf 729113)) (node (lf 2072701) (lf 7010591501604692099110) (lf 2072701) (lf 2072701))) (node (node (lf 1288081174635429902) (lf 17046757502) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 16980091061) (lf 126459138850916) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 828750302298963988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 8560172059089269456956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3539297) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 12080021550) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 138001327063100) (lf 5973352521) (lf 5973352521)) (node (lf 16980517101) (lf 140748227035162) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 1144008872412823596) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8855355988668131672116) (lf 12282388643) (lf 12282388643)) (node (lf 114912656949392) (lf 140750776721478) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023603) (lf 140750106132540) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 12416458905) (lf 12416458905)) (node (lf 466985) (lf 9298140900131284402234) (lf 466985) (lf 466985)) (node (lf 14698569931) (lf 792721504877281294) (lf 14698569931) (lf 14698569931)) (node (lf 141304358953183) (lf 7674674293757002055728) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88253503491431971867082756) (lf 1080990363332509798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 9298239994716249522262) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 8191291198819703324692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 8191327250706466537534) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3408241) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 13690830894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 1022431475628900388) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 8191210137324945391642) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 125351036829701) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 9298140896832749518900) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 720658413146783756) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 1044949473497514064) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868939) (lf 1144026464598868044) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 139651667968076) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523604055) (lf 6936768483318561112078) (lf 8523604055) (lf 8523604055)) (node (lf 141304291885296) (lf 1153030368069730352) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 56628003282983) (lf 1080958476085477420) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094107697) (lf 1022399588180606988) (lf 4094107697) (lf 4094107697)) (node (lf 7584161893) (lf 936836693490270230) (lf 7584161893) (lf 7584161893)) (node (lf 3359035) (lf 8560289158177139441734) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 9371783753541599313964) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 1022413882368851988) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 7305757412386998288406) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 1080981565829988398) (lf 3288719405) (lf 3288719405)) (node (lf 14027432133) (lf 140752723509296) (lf 14027432133) (lf 14027432133)) (node (lf 141303419314385) (lf 846768000148668454) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068439) (lf 8191147079233580695564) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338862825528) (lf 1153024869706203172) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 846764701211852940) (lf 15301927012) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8389107765) (lf 1144046255204073550) (lf 8389107765) (lf 8389107765)) (node (lf 23623090264) (lf 8191291195521168441358) (lf 23623090264) (lf 23623090264)) (node (lf 3326221) (lf 7674728341350577111096) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 8486466138791496826924) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 1022435872735952918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8560262110191096102934) (lf 1941613) (lf 1941613))) (node (node (lf 3154239499) (lf 819749699241558060) (lf 3154239499) (lf 3154239499)) (node (lf 1080961228892078224) (lf 8043600170231632674868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5436465229) (lf 1044959920871243838) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 882806692772347960) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 1026920779659116598) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 963872580610670650) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 720658413281001486) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690684) (lf 8560118003799113007142) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 4228341815) (lf 131956831289446) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644005) (lf 972865490375082004) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408159) (lf 1153030368875036732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598041) (lf 3359079) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 1144013269854748718) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 124807858618438) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 7674638252865355120666) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 100064618266670) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1035926877187457076) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 140752723771472) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 972881983854805054) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1144016568994218042) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 9372080998813587701818) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 936836692953399310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358756543) (lf 7010609521500759752752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517413499043) (lf 1144040758250029158) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 9372081016405773746266) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 720660612841160726) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359023) (lf 1153030369411907652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 639022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1022418281623388198) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1153035864151556122) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 126452763508782) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 747685508469276684) (lf 47834326425623) (lf 47834326425623)) (node (lf 974935) (lf 140751985180760) (lf 974935) (lf 974935))) (node (node (lf 12684894363) (lf 117656804573262) (lf 12684894363) (lf 12684894363)) (node (lf 105015911276699) (lf 9298239989218691383372) (lf 105015911276699) (lf 105015911276699)) (node (lf 1040479) (lf 1153018271159943182) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 8191327243009885143088) (lf 3195139) (lf 3195139))) (node (node (lf 88858040197222780681601030) (lf 7527082324569524437036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926021652528) (lf 1022413881831981068) (lf 175926021652528) (lf 175926021652528)) (node (lf 132506789404901) (lf 140748227002390) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 8560262142076933308496) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1153043564893814872) (lf 548871)) (node (lf 127005875314855) (lf 8855247897879028072492) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584323) (lf 140752723214348) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110461608) (lf 8191102048734865047574) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 131948912164910) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1022425978204897318) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488510795824) (lf 792723705108496420) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 138547525812270) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 102266795671606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 882793497290637324) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 6789194542823244169252) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269901) (lf 131950321729614) (lf 1269901) (lf 1269901)) (node (lf 9224227824150619963546) (lf 15301640270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 7674692289463813898254) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 1153049059767681072) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 11543363628) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 1044959918052671508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 1153024868766679062) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 1035953265466703918) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 1022431476971077688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014896) (lf 1044926383753330726) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838921751) (lf 1080962875541815348) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 9298140897932261146678) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1153024868095590412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 8560226089090658467876) (lf 1040507) (lf 1040507))) (node (node (lf 6375563279) (lf 16107233392) (lf 6375563279) (lf 6375563279)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 8560289127390813863950) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 1153040264211398712) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 9371927868729675431980) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 1022424877887946778) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 828750302701617178) (lf 8389501029) (lf 8389501029))) (node (node (lf 9664848006) (lf 11543085063) (lf 9664848006) (lf 9664848006)) (node (lf 3959873587) (lf 8043618184630142189620) (lf 3959873587) (lf 3959873587)) (node (lf 5436448785) (lf 1022439174357893188) (lf 5436448785) (lf 5436448785)) (node (lf 2023669) (lf 140749837697080) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1144014369836744758) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 8191029986742780477454) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345131196) (lf 1153025969352065062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 1035953267547095140) (lf 12013838499) (lf 12013838499)) (node (lf 516151) (lf 139654889193596) (lf 516151) (lf 516151)) (node (lf 8707908163813707907236) (lf 1153018271562596372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 8560289152679581302844) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3260777) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 963870381587218478) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 17181728928) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 1153022670011826202) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 9060335662) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 126455917625396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 140753059471464) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 972885282389688388) (lf 958565) (lf 958565))) (node (node (lf 10404369013426299748362) (lf 13690830855) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 101716906541208) (lf 1144026463994495052) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913219788) (lf 6493992582353198022670) (lf 16913219788) (lf 16913219788)) (node (lf 9445881521099734106302) (lf 1153024870511509552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 810742494416715820) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044470) (lf 9372081021903331885156) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870067985174806694) (lf 747685509140365334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 1153040265016705092) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 7896026213243641315372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8338874188302428700867) (lf 936826794463068174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992018976014504) (lf 1153018271696814102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 14630469678) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386436) (lf 1022420481317765168) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363537) (lf 891802896910827556) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243006692703223812) (lf 819754097288069172) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1044923083876270092) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 8191147092427720228900) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319061) (lf 139646903238734) (lf 1319061) (lf 1319061)) (node (lf 4094124085) (lf 981902372551442510) (lf 4094124085) (lf 4094124085)) (node (lf 140202699612375) (lf 1153024868229808142) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 7969840217733447778360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 117659287601196) (lf 12416524455) (lf 12416524455)) (node (lf 56630687883331) (lf 1022408384944848918) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958091) (lf 1153025968278323222) (lf 1958091) (lf 1958091))) (node (node (lf 11610988683) (lf 100064618266629) (lf 11610988683) (lf 11610988683)) (node (lf 91882494582086001678942224) (lf 1080990361923141678) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784527) (lf 1022424880169648188) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818463007429755056) (lf 855780696961564720) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 819738705199775878) (lf 1144013270459334708) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 9298239977124063477814) (lf 135802102669463) (lf 135802102669463)) (node (lf 729175) (lf 8191327223218675843084) (lf 729175) (lf 729175)) (node (lf 2089211) (lf 7674638259462424887334) (lf 2089211) (lf 2089211))) (node (node (lf 6375858199) (lf 16912539772) (lf 6375858199) (lf 6375858199)) (node (lf 16980091067) (lf 131956025983066) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1153003977911222292) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 8191210156016643063868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 9372026947921477763116) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 138000521756720) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 972865490777735194) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 1080958476085460999) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 918833285265195060) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1022435875957178438) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 972880884343177276) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 12482723845) (lf 10805780629) (lf 10805780629)) (node (lf 3825655849) (lf 138550948364346) (lf 3825655849) (lf 3825655849)) (node (lf 14967070931) (lf 7969687072256372719630) (lf 14967070931) (lf 14967070931)) (node (lf 14093884496544902398014) (lf 1153035864956862502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1135032459483644004) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 9298185951520720978006) (lf 1040447) (lf 1040447)) (node (lf 57731273252903) (lf 1153025968144105492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 1153030369009254462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3539307) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1135009369000722478) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 1022420480512458788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927759) (lf 1153024869035114522) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 117656804573230) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 8043744285419708792884) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 140750777221190) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 1135019265209892940) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 126457528238156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604059) (lf 8191102044336818536462) (lf 8523604059) (lf 8523604059)) (node (lf 141304359002353) (lf 8191237171017337569328) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 963864884029014060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228358201) (lf 9372081028500401651824) (lf 4228358201) (lf 4228358201)) (node (lf 7584161895) (lf 855771900197453846) (lf 7584161895) (lf 7584161895)) (node (lf 3408183) (lf 1153035867104346182) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1022399588717477908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 8191183113528157863958) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 16912449582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 1022431476434206768) (lf 13758980293) (lf 13758980293)) (node (lf 141303419347153) (lf 140748495519780) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 98965106835508) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1153011673955860492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1153022670682914852) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220749) (lf 14630838362) (lf 1220749) (lf 1220749)) (node (lf 68723570860085) (lf 1135026961187029070) (lf 68723570860085) (lf 68723570860085)) (node (lf 17047478486) (lf 1153025967741452302) (lf 17047478486) (lf 17047478486)) (node (lf 3244301) (lf 7969849224932702535736) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 131952938975276) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 1022424877619511318) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 8191291199919214952470) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 94567060062252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011240) (lf 819754093462863924) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644900102929465358) (lf 140754334220348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 140749300826160) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 12214919222) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 112162668904506) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564376776) (lf 7674512145478718750734) (lf 14564376776) (lf 14564376776)) (node (lf 1711436586065756268) (lf 7305739406784581795878) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288081174635397134) (lf 981902375571374166) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980091053) (lf 131956697071716) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280612) (lf 846764700808478740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 1153029269363392572) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3391845) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 981883680853491758) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 124807321747518) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 6789140494130157486106) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 98964972404782) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 9298077846437966217268) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 140752723689542) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 882809991307231294) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 14563942553) (lf 14563942553)) (node (lf 466969) (lf 9371927876426256826426) (lf 466969) (lf 466969)) (node (lf 14698569883) (lf 828750301896310798) (lf 14698569883) (lf 14698569883)) (node (lf 141304358953151) (lf 8191183127821809025072) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274378863047984037892) (lf 1080990363466727526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 9371972930014716657754) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 8191327227616722354196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391789) (lf 1153040264614051902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3441009) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 963882476215304238) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 1044959919126413348) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1153025968546758682) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 125353251864622) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9371927873127721943092) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1153003977374351372) (lf 52232775721031) (lf 52232775721031)) (node (lf 138554908639412) (lf 140751448309840) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 981886983751221386) (lf 638981) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 8855419052257054507084) (lf 105016045559963) (lf 105016045559963)) (node (lf 778327) (lf 7010555459613533536270) (lf 778327) (lf 778327)) (node (lf 17249059056) (lf 8191291214212866113584) (lf 17249059056) (lf 17249059056))) (node (node (lf 30239724199971) (lf 1135001672419229740) (lf 30239724199971) (lf 30239724199971)) (node (lf 1441185969646010416) (lf 1022401787203895308) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7047258185) (lf 972865490509299734) (lf 7047258185) (lf 7047258185)) (node (lf 3391803) (lf 1153043563685855302) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 1022418280415428628) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 7674692293861860409366) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 1135024762163740718) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 140754334122032) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419314353) (lf 855775199403425830) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 981883683873701940) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 138550679928886) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 8560081960708442816524) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153025969217847332) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1812127759) (lf 15435874309) (lf 1812127759) (lf 1812127759)) (node (lf 8389107757) (lf 119861129461846) (lf 8389107757) (lf 8389107757)) (node (lf 23623090256) (lf 8560226076996030562318) (lf 23623090256) (lf 23623090256)) (node (lf 3162383) (lf 1153030368606601272) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 8855401020266358947884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 1022439171270885398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 1153040261929697302) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 837764097616855084) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 9297978767246163886132) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 140754334236734) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 936849888300892216) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 1035927978913873974) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 981886979388588090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 6124994650483552600078) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 1153022670817132582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2885984291) (lf 1144031962157006934) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 999887088139354132) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 8191291220809935880252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598057) (lf 3424615) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 837769590141796398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 124808529707088) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 1153018271965249562) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 102263507337262) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1135006070466002996) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1022439175700070488) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 999903581619077182) (lf 1728691) (lf 1728691))) (node (node (lf 3959644179) (lf 112159112151116) (lf 3959644179) (lf 3959644179)) (node (lf 101717040857256) (lf 13690847308) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980336845) (lf 972865489972428814) (lf 16980336845) (lf 16980336845)) (node (lf 140204310388927) (lf 7674692308155511570480) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125905692565667) (lf 1135039056419192944) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341879) (lf 9298194966416557129828) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 7674539171474529533974) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 7969930296323065118788) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 117653516173358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 828753599156125734) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 8191327230915257237530) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 126452897726510) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 8855473082258443518004) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 792721504743063564) (lf 52232641372183) (lf 52232641372183)) (node (lf 974903) (lf 1044957170078908510) (lf 974903) (lf 974903))) (node (node (lf 1319067) (lf 119855827861582) (lf 1319067) (lf 1319067)) (node (lf 105015911211163) (lf 9372026965513663807564) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 7010591488410552565774) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 8560262124484747264048) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 810742496161595436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175925887434800) (lf 1022420478901846028) (lf 175925887434800) (lf 175925887434800)) (node (lf 132506789404873) (lf 6789140491931134230550) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 1153040265822011472) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225c43f86c48f1b1e3403047a391221e8a8b0c061014a457e3ca8788979715ac2b6856f17252e3e5e58573173115d62ba8579171d457645387f1911a1fc2440c88d11021b123cfc88f0f3d456e418879591221e528acc3eb067d455e0ab915581ce02028a9c0e9010145463e287888f1b1e3408788710f4d453e3c588851065453615980808f8f22143e3514b93a2274c0405149823e06ca8a3c19b04f1451680a83f6a2870564040514189ce102c21d513f868e0cfc07f814b026144f607481b900fa136a811c3ab204544ee16d82d908f91ffe3ff8813108944e6397870d0cfa1d9a89bc72b07a62142823d047107544d61cf829d1ecd181e303910b81ce06e285bd10b0ecd20e6446883890d3188c34190b710d120b6429882ca26703ac040513190261ffa897c7f310c321ec430512d8cee02fc450c29d05291d3645087f50e4e1d3435e836ca257412444950a18e560ef4850504f8e560f040b2912306de1884827512989c215ac2a251278e5605942b88548a24b03ac26e807f0579448e1e090188f0b20ec3c291219092167a88fc7330e8e1b3c1c1511da18218ea88dc89710951dfe44a877f1096167a413c8a3104d17562d385d4a2330a6c1fd50c38862174241ec83d2185445e06e80c4a22b17ac34251138c0e444611c8366a21f0e7c14e83fa8f6f223c3db508da11a0182435c86b112e20a2280c4e10a0144362ed860a8fab1e143ea510b8daa0e0a884c6670e9521b64368622a20f19ec3b251058e1e1d92881c0bf036d440639287030e9d433e39986df05b20b6c867855ca1ff1dfc44a50b38e5211d432690b2a1fb1b7416c82db08fa18ea87cc66321f143ee12583ab21f302d413d50f7914620ea861c7290a92151c30d90c28ea31c9c3a850f58e6609440ba8388a1e719cc3a8476b8cf61daa878c7250c9e0e7c14e873d21df0fec876c895112e202a875c59f208e209a874c1271c592146382874e907b1c9445088a50f0a1dfc449883d21d11e063c08850a1d315242a386150d6a1cda29dc0ff026d14de29b807d0a750ae611d82b4856f0ae403b82b68a5320ec3c288730d0d148e29486d30a45439e33a87270e0a0f743a650e58e4e1cdc3f290e38e4e1c04336874ca1c31dbc3b350df846208ac2e250dd8b5616bc10650db8f0a21a431150d98c460a4c43588970fbd435e3118893114621a2421c781108543562c184770ce61c9c35886b50e9613642a250d3912e20f2868c481219f11fc016447d88fa11e401644d989b220f2866c6e12197026c2068107005943261d6866104ed431e1558684a18b217c45350c38d761d2a860c5ad0b5e00b285fc7030b121d2a412c87b104942f634290bb912a225c43a50b9a02621ca85bc8a310e542d6331906ea16722943bf883d11421e1444987370d6a1512858c667215f1c9c3a650ad8b521bc432d85c4a15716a432f906ea15302d413c47e5a12e22823c1c7830fc9217e446885ea14f091c149436186c2188a2eac4310ba9429607182baa14702d413e50a1858e0db284fc621096d42760a6812e8e971c9c3a5509b82b20d9a84cc83b212f228c44947e190f61f8284ac727048e0f5c14c875321271f8443d88a8a1230324063802100ea04c2847c0f70239082e027820aa11b21c43c6508b85ae1b840818340a113100c21e45d7809e175c1065087807a08ac0e181ec861b00dc0a1811486070c0c367830ca10b013c116820a81f703f407d86e0a1070b341c15081825e1c5c098507f85960d0283ec6d50dbe1482285c5030a161b8283dc03b02a20202833c5db08c2419a83cc1c303d541de0278249041941d676c844d1dc141ce837863b0e6205da838c22d045609da774d0711dd2113c77a507188ae114c772506f8e66092c31d40018016000420a5067809e419a836c32507c941ae027822f010141a623d863aa0cf083c015843ea0cb146428986e0a0c701442308080a0c33c0c3408ef6a0bf370c3ae8dbea0bb16ac397870d0dc1416e0bc817d06154166235869d0c191f1644887c4a0ab08ac82a505782aa06e282ac04f0386083a40ec88f10391cfe449873ea0a71c943fa87fd0f0a1e0444988430a8e152435a86150e7d41461ea80bf0369413e361854aa09b092c13e81870711412e396865b0de21d1a43ec46b0101184e309873f11261e143fa887d06da187c36246138c26185c362836d110222343fc504991461fd2823c8a3109113663bf88a489a7134c03c84d8892312f42398490a01f403c2ae5045897a167a816c5a50dde192c816504386960fe2820c2cd0615170e2d485c2a07f1c5c370503d8e4e19cc23b874b0d761512408c783102140ee0b28372a073404c4245037824e06ca81ac6ed0c9e0e8439c50338e4e1d3c3a886b10c221ce2814c36f0d6e40a2818c8a50fef225c3fb502f85860db2816c1d30b7140ae1a983f8a0530dc430b8738a04f119c30650258e4e20ec41e87850efe224c45287370c221d2a811c24b070d408616983ec8ca31c9c3a788a50efe20f423a8651203e1afc2a2501f8e4e19d4121874d0c4622941b0c89710d50d7e1b0807b06bd4076372864d0e71406e29786fd0dd20d4c38f50198e5205941b85017853a19d41e683f70e9a4056404901391462282808c64f073e1cf2807c4ed09de00b2806c7110ed9181e03a807b05791816302807f0c0d) (ReplayFast.packedGroup 6 0x183a8f8c42b023e149a076c18701d947be77b8eef095a35928f6c231041547ae20a880700c147a61d783e8a3cf214c443441f8cba107c2e151c58cb647128f2d0ff1111478e07f91e1829604ba8efc1590a81477611e8608a3b71b9c2f6871ca3b3092c1c451d7847a18328eac3a70711474e11c835ca3a3024c06451cf9e063bf48e6c7191d8d472e0f38304a393193c39c51c78452086c44151c58de2170a8e1c093222d470604980c4a37f11d443751af897a3faa8bdc64d0e6d459e06f80c6a2ab142429f513f88ea1512894c23b0c11438623b8544a18703fc09750b78c9a4392851c52f0e35425e1238372a12b08ec306509181ba031a826c243108d04960918125207b1dec3be503b806245ea817c72522cd40a611a8362a02f1ccc82640c38096030a808d199227d403e398900e91471c9481448978e4e405a448c7072185223e39790b6911b19d484a488b8b0640f2442c72b2075220e2d391ae90f71cbc84b48798e5640ba2e8c5a70ba121c611c915490df1ca4894486d8e4a4042433c04d2121217633190a290b31cbc87048518e4e2142000c45100010dc639583708b6b16942da41d7806a075a0ecc03503b1075601a81d4882f00dc20b4415806e105220cc037083102a601880a8815700c405540a580620292053c031014d02b601880ac82530114094411180660442060c043018107fe02381fe83fb011c0fe41158066045220dc037083508060238200822700cc089410f8066043a219c049086510d602484348e9f1c9c3a745d38b4e174a3ebc8970fad215e44b885690a7228c42e47ed91461fb23ddc8a30f75206643888188f9321c43e4479990e21e6241ac87110cd207e4388834902f221440b47d1910a1f423d2c8850f49204e442881e8fb7204c3ed47c190261f023dfc8530f7d211e43d886c906f21ec43c4823911a222a3f4c88d0fd1206e4468858900f201c40d4805900e20da3f3c80710451f4e42388048f9b211c3f347cb908e1f4a3c8c8470f95003e448800e8ef7223c3bd478f911e1f32362c8830d89188e437862280c31e4403047898f1e01823c3c78900c11df63c38060801f1df400750f38e4e43ca1b6c72b06d90dce395837286df1cac1b747378e4a1cda39ec7250e794076392901c8ea71c9c3a945498e5215222a6c7290a99151639485448a8f1ca42a3454b8e52152a2dbc5a50b6d16e62d285b8a35701448d551a9809646a28cfc5ad233d4276026909ca2ef1cbc8bb51178096445a8bac5ab22e943ee33190faa28301448a050238e66408a3b5c72f0ed5441e3979106a20b1cbc8825081809a42022ebc22d0bad46f6115820aa1bf16a486f508f8076423a844c0512111432612590c88a77013429d50bf8ce642fa841c733210541e61159078a0cf08c48335059847a4162106c04f0419083e027820e8427013c109443f80a210fa221c051088510f6028843c8877014421d444180a211023b4c72f0ed11d9e39787668ecb1cbc3b2476d8e5e1db2806c72f20190846027821083d700f40f5438b8e660e2a2aec7310ab907362d781cc881f16b420740c9809603222f3c5ab0bcd04c60268130826701340994137809a04da09ac04d0269031e02580c6818b012c06240b7807202da08ec03b023904be026812e8b8b16a42e245c98b5217222f2c5ab0bc9178e2d585e28bc316ac2f045df8b56177a0f4c03d03d107c601e81f083db00f40f641ef807a07ba211c03f0845108601f8420884f00fc2134425807e1092214c03f08510e0e3998382870b1ccc1c243878e660e1a1c4c733071140d639290348b8f16a42e345cb8b52172a3a3c72d0e8d46b602591aca33b00f48ce50dd809e4372435c86b0c45345e12d82571a2d1dee3bd800ea377035c75f40c38186025404b863a821b018408687a30f11293652682a5055627da526cab1053a29328dcc43f0b5a102c37051b78dc2042404e51b58c6a094412786e1236713a4275802c813b18d4319809d218146c60148021090546be33685d2a35b037c8d451ab881210f28d4c0970189469e32581d304bd46960288522a34711cc25e84b6a343365c1438f46a33f117c232840ea33b01a400e81eca3373b646ad84ad1db54666026804f068d465e2d386710e12465a88dc6eb048e1fd61eb87f4912b446c44a519783f6174a3fac6750e9b1c943a647d58faa1fd239fc6eb0c8e1c9439f51958dd6191c39cc7250e71464e12582788fb321ec3ec51918fe222628c7c03b007a308463782e31941405680a83f8a31b091c850473b8e4a1cea817c247205d462e33c86a6a12f0f8c8bb474d8e72425c3a6482b90f620aa8c4c3cd0786237a8c3c89f10220fda282c5050dc145be897918290b700e401e916e8fd70b9c42d887b0fd546161228391214145c614e9170a3070b041a58318a30318c435547dd91461f728bfc1d318dd45f610b8c8aa2bf457c030517b80c2457c056516f849645ba8bcc06d00e20ad28bbc67b0ecd45d633c85e09d1300f401f8e891d8a16cc75e5173a09220228b8c243052520ee41d88a31092166a8b7c3ab04f945b62ca8f00a2d721ec42d51698e5e1ccc1f545d18cda17423c5c8850f1601828a7d14f00c14546030915103a9459e37586470b4a0c2418381cf071a16dc39c916590b2223444c5163829602023d6c88f0f5945560aa915490ff)) (q (ReplayFast.packedGroup 6 0x4b5e36e86d106854b5635c86c125a742bc968d03106d94b3e11981eca17b42f439b52cd846a07aa965c2c106960b9a964c0e720ad2b2e39988330e661cb49648acb07222822964c7330e5a0e6c1c78a1aa58f022c05b52c589ce1492961c8230e394b062708bb0a57f184485747d78fae0fda95ec6bd06d94aee0a882f706cd4ae610c8200a56f19d4123874ca56b054418552b3864e04d294dc07700ea0d9a93bc32702960d92933c6e915d943ae8d98524a1cb1c0487190c50ba1410e04580c4a07301f41b24b9d9046229a5cdc1bd03a92dfe13581ea96fb037415a49f58dd64392419c39f07260e744fd4121a1d6158c09085610aa627d44198b7d173619cc25e83cf15631d44543d0390b3d20ce9338a87114a43fc41949f5859a476454388a9114a20ac87f8ab110da27d2090d0eb0ac2158c0908bef16fe410c3c0859f097a2e72932c64f0e7948b6125922d24c928ae39982d3207d288e125838693eb28ac51189f4a45b1b3c1c44a87a50248b4543515b878e3b8a558cab1173544b60a48134a1e3036c06350eb8242165242ac1110f461eba090c8550ac604825e4c19f1ab504860908bae8faf1f5c4054b95878e4a6a5bbc3cb2259215642a8af38ac249da558cb7d24922ac24e1c2d3068121560908bd910aa2ddc3ae89c317922c741e38127172a408c85a8a4315e621b48768ad4972b05fc29d8dee96ef2f249358b1d078e049c5bb8b9521d6290a5cac24b07560e2416682db15e604dc1ce8e2696ef05fc29d8dfc90ab04845ec8b9516ee1d7442a8b1d13870b4c94b8aa1253a290a42ac1210e1e2e545bb875d0eb243c44368a431386408c94b885502fe1b3c36f881122b543c61e38121172a2ddc3ae8759113a1e044e190eba1e22a825bbd26b163a2a841e380bf21e2290c95990eb16ed4ace1d5824b21f6217411982bb01ce03746b2515b8e660f1c56a8c57243a2bca821d15b1789270e090858f138627145218b950b3e408c94b84bd02d21b7416c904316ed4ac6372873aa55f0b4c1f1928f25214ab61c283870daa18c43b352ab85a60f8c1c252a98f321e9a953c2c3071e0dba952c07505754a8e20584f0a53f1be43a7529b824e1c2c94d41218242159493bca9516e22e24875d249097a43aa511d2491445499633083ad0e8d48fe0b2923ea2b70f3c949483da2b602a20d9c0ff026104865e1812124ca49da090c1b302420f3c1e58ab28243499409081b3107a057494f52a18d76186c2a2529f85a647643728a370c9e43c49448ab2907b20f45e241b382420b4c1f181b302ba0e2c318877925214a761e590f0836749940d941218a860482932c543252a1de4932529b86960b0418d52998796090c927529784960eac1c152958e921652949c8ab113a1d443a786110d621cda451c1650782228a891c247224548fe1c983c1247d4a4638883e30ecd4a3e318838aa4cb2f14947926491470e4c4515265a4ca21143e08b4d1712414454a528f8a8649ac0908bc2a51b19843a3528b85a61b82944c6f924e54a0e4228843226222ac941528783a61bbc2db43df87be2142942c62106e54a0e1ec87510e9e187435e8372a5030f8433a8750a4ff1bcc3a3527d85aa0832442c3d5048e221293dc6170e7149e637a86e0a4ef49940d9527583a60b9a935c3e305a61c449358766a47b079c18551f187da42d2090c1210b2943f61d39082a16b0e9c92d504388fa42d24c2c2cd236a420a090cb1d078e26140904ad5873a410a419d17b0e760e7456a41b7836e47c44194985878e159c54a815d21e21ccc4d289a7146e0eac125866320460e243b190fc906711dc33b84b88243048458e434f86a21c7a090c567024206ce2a4847717110486422884321ee1f04408889d109206cc0da886d0b3e1674022812108aa03441a7923d15290d3e24289851456133487d883305361e2c1a783fc8c471e0c31151cb8dea472a939c7370fca1d3a938d1b5071149be38986e0a4db1bd42e1526b8c620e2c0c48382a4d3022c01652678dda2ba2932c1651699498e0a3812ea4c3079c2e2525f83f60a4a897c1fb232e44bc18c525d830a0e2292dc2cd0709413633b904ca4b317a42f0523d87b648f292bc3d1058e49560b283730c42449a929c6ed0e754946411871ea49f02fc33b8294a49b04dc29d81010709492e03f807b0a81492605f86772345491e372917a8a03049c28052458c7209ea921c477017e19dc25b5241858e0dba91fd05306dd48f623b80bf0a9206d43e08844a23b08bc108417582ea05cc1bf911ca19b1d6c3ab90cd20dd48ee0ab8541247301e40dc52378c42153291ac29d07ed48ce84c8548a46305541b2522f859a0c1a916c3cf21e547661d591d8a457052409752298afa4112913c7a30f0d48960f3865f0b95488e30a8736a4431d3c81c859ca43f092c1c1521d859a1b828fcd1f90e75453e8a784cca4370d4c1745219908622ac3a75217914a43fc39b52158c8e1bac39b5213812a0322908c24b2105483e0ee8276a41b101c210520b8e1a19f43b252098c9e0e7c39c5025a04a151430a861b0e6e1f943a5520786a63aea902c3cf0e9d480e297859ca3ff210c2a350df8bbe179431290df23fe082a900c7e50e7147fe0e185c4a3fb100c21d51fba2560dba8fcc89d0f0216728fbc35323eb02fc6c251f38cfa1c342f385df0462) (ReplayFast.packedGroup 6 0x4c829a6c23305694d2e2b8859ca69342bc30e836ca68f1c749a2c82310ed4d0e1698382a18f191486353418bfa19e4352533f8cf644125cecb9d215d4cf62338428a6774384421889d0e794ce684c8546a66f0d441de9185266b45cc1fb53338e5e1c44998c2cb0dc14cbe15583f6a65b199c32184c50d054cae122836ca6531c543705327847a0d92988c6670df217d498890aea64b1b541825317a62e22a2961d2c3114d4c8e2fa93218b6e1c7442bc85711114c7e07481b8a63b404c857531b85a20464183531984fe09ec0ee824d00594c5e41b8684a62b404c3a553138dda0e5c39c50b9a1721d2a930c65f24c126163998984a62342e4341530f851e07f2986c2e303a94c2e099930982060404370530781e20442252c6250c5e129a24dc4a5093618ea982c2d9049e0e22981c4470802043c3d58414a603052c117832b06c5000600080a6a5ff0be408e52fd8ca6182a97cc6f50b951ed63f387b4a54b100420a47cd82160b8c1848ae48f1319f43b642af8f121f341574435879a0efc1e28b0a83af10d40eb8f0094ef1054265c8070f39075e2bd84cb054a075c53b500b80fe40e2265c4350cfe132c24284c520163bdc3e88eb6a01701e403f82bb1d6d1f4607584dc899710d40eb867f09963adc07192f71dee166477e82bb00fe01ec29c44cb886a19fc3e884cb1d6e4bdc77b47d1886a075c33f900b0fa235940d381ad1caa37f407f8131247301ec95250a9801a07f23e8c4351a22037433f82bb047208b4119823b042a0adc12a8435015a1e5c7818e971d523b1c3e387d1037a4bf2805c4351d6d3bbe3d5810e94ef15dc53f49f382ae06e221aca77086a2a6c0eb920b0cfe402c03c807701ce183497c92ff054a0aac34089f31ffe1c647d192310e221d9431286311ddd402e53b84351536482c8e6867f0372415c0ca807b0c1a0aec97f92f90d023f041fa8fa294ef075c29b443583ae10d4303c157247242a221ac4351536075c8019007098a19fc30392f9054a14bc53b460781ce0aec11c823b1f521c6480544359536075c33f8435054a14dc26492f8886b181c12a84851536075c29b8561016a10d480190071a66130c26580ad0f2e1e4c0ca818f02fe1e943cf8fc91bb63a0c060814301e636a408880db05c2415c7d4500988c21102303c1d70a6e181a4f9c9ef13e614bc2f79008a5ff40142cc90088c0f2a6c0eb867f0c0e4be415592f31ffe401c261857714514be67c28f810b323dea979c52f145d473603e81b88f57201c3d550a982ae14fa54dc67f227910d621a856b0ae62a0221aca9b0ada29fa0ebc43503ae0aac152829b220a18c43128eef25e627aa777c195032609ea5b1d049092720241fc443583ae44143188625086a124c15582a505363bdc83084c3098a08dc4f590a914e5124e21a81d7241619fc77b8f0120c2166477e846d0c1910d60eb82ab055a0a9438787690cfe134c24284351e02124c26d80df01ca3594688808501521e4c3cf857b0181124e235845d08d23c0c77e852324ee473221ac07f00ee136a0ebc67f03ae4bdc97c41d78cfe124c0eb80cb09960aec21a8ef683af124c979867f03ae13142648ef683af124c90591050c62189438781d70ed1132607382bb086b01ec0dc41d78cfe0adc0eb80e7032a064c15d823304f9075e33f82b704aa3c0477b859909923bf421a82bb042a08e411d8233045a3b1c7818e971d5206f402381d70282370c0cc8813832e09f20ebc03504aa1e1c81d87c51a22075c05a85eb16c510d627980e301ba34446b28031015a010c3cb879310261e7c06081a7035a39546fe818501fe14446e1909d1dde0c9c19a84351d8e3aa40fa81410f154bf60eb81d50bd60d2c0ff4493a20a18c4312870f0ed23e147bd8eb70986132c26285991f02064c6908195031e05fc13d8dc7092604ec0a08e0f1eb60c9c1f2909d02020e22249ca27032a063c0bf8f671b8e397c1cd80f3010e124c08850bd8c8242f297dc44d0f154be689e8eb6a5ef03ac26d92f580fe0aea979c67f0af6130c780913d20054bc656a90ed25df1904976c6ed073a1ce2975c30f024e44b471f52e98c5218e413b4345844200d4022813d21190cf61a286d506794b1e0a180f109f604a206cc0d9258d041608286e0a5cf037c06252e581e2043a96dd2db1dbd4b8e0e381eca5c316f40f652df8222002405252dd865e0c8c3704ed786661b823c8c7910f35017676b8edd00ba11142a04ed98b7e109276bc4511dae11142258ed90806115476d9075893a10823e1c0f3021d1ece28d843a80bb017476e84511dae112c76c8403088a108402e8edd08a23b5c22a849d1db51a2e3c787c2893f1e443d44493a552029a02ec05d0a6d017e03a84d480bb01d4222805d09aa3b6c224844f1db23b5c201842080bb4b7c76b84f3029a37bc0a98db901e2056475d805d00be11142498edb0892115c76c8ee10806422421285db0b6216fc74f8e8d062a06f4171812903b21e443d94493a5be3b5c0ac814d00ea01ec2228493093e136c96e90750a1e100c84484250d1619e42f092e10392019c037807b0d9e171410582d7059600b412681e8a5c307241a0820aa5bf01d42228453089e3b8476d84db25bb1a7477140c1810a030296dc1ad1bdd1a2e2228c5718b2136c26a86570c761a2c33c843d20e94b6604580d90189))) (q (q (ReplayFast.packedGroup 6 0xb846248cdf18a141c62d485ad084e316c31a85ab04aa061c13d8bf9278e31942ee8c5f0d462ef65de8bb70fa717bc5da45dd891a0354056430da70230642d486610d960edc2b285ad084e316c3a386350b5631140ce80f3015e0c3463286050d3a4f1c62f8277189a113c838823701ae312c3058047043211b4630814327510c369c083b7033a02bc2d486610aca16b4213863527861cd436d86dd061a177408490c10f5301ac03385408bbb14dc36e85ab0b5e1b2c026814d0bba1434860854118ba318c096807f08d20d941078c5f060e312c25585cf15b90c366228c1918b6314c36d86dd0b521b2c12a8c61061a1ea43e983a306d6315c9da90c102124f4c624830b27af16cc57253d384d631341fa8c51277708d493b53b58b5216ac4ce85ed13454e0633086cb076e18d436e8193031e09f413d93bf01ce415c183479b8cc20edc31a82550e6a1e5c3cd87a50fa64ed49e9827d04f608cc9df938102fe4eea9c0c2dd0dba1b2c6298c450746061460c8307022a04ec615927727014f4e0c3819318894ed63cb87a50cc20edc39a93d3032602bc0cb8c53183203cc9da8c5127ab0b840a08110a76b057431a93c327aa337c9da8276a7ab30640798c530f361f4c3cb87a50dba1b2c12a82dd0616078c1d1811106d604ec62b927718554f4e9e9815d0cc20edc31a827b17f24eee96493baa7a7057433083b70c6a027c13e827b277e4eec17c92c903394eee3308635076e09ec13e93bf0d961d1c11986dd23b24f0c183931b031e046c6288c5307de315c9dd809d01ba0aec9e8c76f07d54eee31a827b04fa08cc03580650a824eec15d53cf82b24f362348540977b16ac2fa85ed17794f2e2d485ab15f217bc57d53b58db61b7411c836700ce052c08490c0a7674ecc664844f19b545f69da917d18ed4f261728b9aa78f1a7c30250718c6a4f0c36d86dd0b5216ac2d786cb009e41c4107908721820c1c1958108a78b0cac10753c3807a00e413e53c1810e02929dfc5a90b5e4b3a9dec1530a81304606b80cf18214eee34f93b898374eec61082df18354eee17082e318dd4ee66288c61276f1c6463252b586be4ad41b253b58446087463453b388ae114c6615151837a45429d7d3af0f0d4ec63c587870f2e4b7e3d192dea75f1e8c08a53ad8946109a9d5c0dd05754ea6019810ca74f0be466f538b8d024e2a63dcc7b193608646454c7b844e087463d53a598c2318c2cc8c5ea747056422f8540a74301f403f8366a62318fc988539f95f617b457f539d8b5216ac11e860b00fa0d9a66fc5a90b5e337a9cdc5b318b54e660a59394a72f16a42d58ba30bda2e829cac6d10db616ac2d6843d0a4d4e4e236860aa7231d743bb4ad386a62b4a9c7c5a90b5e08dc0f6538d8b5216b4212538b850e0aba9c4c34907ed45be38483c5232e07ec8b75387856208f43535385862a30aa840c03b21014e0e63b8c2705c632a29c0c3c118ad4dfe63685b319494df607284d4a60308341a152618f1e1df266fc23503d933466288c4905c6306261fccd119be13ec61f508b845a0832840c0f9011a4302833c4d50d55304e3b7910682d705bc0b5802c9337199c48dc6f9215d22ce37a9260867711848334053808a014c6a44333a10e4dec02ac65f0b85014e0238d710092366c19980530656361419d85dd1b4a22cc230805491671bd40238d71009242046cd433b8092366c19d85dd1b490cee8478d3b008e35c4029832b1b0a0ccc0238d7112360b8c6b690870b7a015638c8daa80a70ccc0248d9b067614446d2899b00a6366460a86f50b76304c6d54053a11634ec4cd80491b360cec2888da50a3636a40238d711166014c48d804d0b3235946d0814901d20204835822b1b0a0b8c6b640539b52001c002805300aa0b7408887a71032105424285991aca3684886c0e909a9422e4cd80491b360cec2888da50666011c6b8908f05fa1bd46c290818e3236ac833c231221930562018424933701246cd833b0a22369428d8da908ba16646d0433b808e35c40248d9b20ce36ac19d8da5133601f403f871906ca36124cdc33b1b4a01246cd80471ae2419c6d58137066600a460986f5084a36644cd87190b66361417d8d6c9827011c6b893010e32361219dc0491b36053419d45dd829a144419dc45f0a790cce6b28149008e35c40248d9b182a304c199833b0bba147e984812e8677011c6b880491b363054609922b0052009c080820f0a2e01fc21f43339aca05240238d710092366c60a8c13066a0cec199832b211604c428bc5170a3e1b8276bd0811dae04ba847c147211d4dee0e181e885b30b641278382a3db179c8f685dea6f3172c11b85c294e713142618a72a6ef197420e85caa6eb198c13e53739a4a3c6c12c8f62a6e3038c07584a6a6df036c8e0469b8d361a4c31d50cf8dbe433a928c639049e09448074851879221441a89251114d4db61f1900ca62b08f40aa8366910f4c54443536b804e07b29b4c655204b0ea493f46af8e06138481246ad8d5e189435648918b4e22429b3c34d1f4d4d960a48130a1331cdc84c90e0a6c7482485d90c6a6c31c44945535f898619043bfc77f0e6d4d762c7876ca6b7049c6fc5359829604d29abc85311254d5644d88370d05433e2ae8481219d4d4e32f827aa6a317d438d528b8e664a2a9a7c76f0e8d4c86325835303a6) (ReplayFast.packedGroup 6 0xd4c55f50278b8a409c2e554b986ca0c22a5bd251219e0e2aa5ac5cb26f207a2880c3cf0b164402a59c3cf0b0e1d3aa58c3cf0b0e1d42a57d0db10e552b6230860ea957196435554a986320a4c3f087f2a64b1b1c992520f8492483aa53c5e90d094c5e1529316a94b36149598d48a94747440648095071152869598135028e0c1aa4fc6eb293e4d14a4c46238cee0a741218622a93f17d4a0b549d8e0a404c82490af0c3a42820bac47b0cae05d2a4dc6470dd616daa4cc5f528d9434636f82d121a2157295fc6f90dca202c40490ff20264afc39c54178cd6505aa4bc209039951b637f946ca92b00f4038803b00de0d94181523388ea48cc90a5493a56a0c12a48c1dd0399523e16691d8a91b4c5c37c83f5290d188e23b8623249d522e32c9489849609daa43c5f525874b0c4cd54858caa21643638746a90708f430753178cce18fc4cd85f5262d469e1cd829d0486469aa40d2910c6251baa3fc393048e465489590a0a32f17b48cb460391261874301547d84964d0a88ac2a5222950c633a858d017e50c43a9537585a60e22967c66326ea4b3c13d5347a68e1a1288fc6610496447a3edc3a104860a7c81a91a70fb6227a900d201215d17ae2f59196a6570b0c1ca932a8fa717d43e95469869a1bfc38e4125808a0492a2cc2d328b149c6399927082eb1ccc0ba40ab842e02aa178c15105e1214637c8850a67715b499d53218dde4c828dac733236946e602891b8a8770e3ca34527f876249fa265c44f099550e6320943aa82f1904a1c535f843a505a994d0dd26514b562bd935e8c33186496a54758cfa51d207ac13f01e9454e0269152a7bf05049ef40a981a602a293cc5a924f14f2610b93c8a70f19649c352a588964a92a3dc13f260d4c36110930c824315a409051db8df6476a924c57b2491518e0719462a82308dca084817846e205aa25c46b28954b8611b92e0a7cf08d49f353f9828e4fe29f1c46727c52e6e10b8b9aa703189c9c052ff82a24bfa448c66f11214d0632993408f6711743d9522d875a48b2060c0cd01812dfe1198b7ea567052c95951c78e02471a441c7011105174638085d090b319ec42c487b8e2221ea029c04300a5305622d8c14a8f311949c647898e1a1e22912c6f5244951de22e91aaa37b070c8de508988b6422283cc03d20f151d638691eca8e70e3c1529468a8e30e74152918725dd51be1f19342a8930b44a24513b88fa44ec0b483888ffb1ff4421854aa8db0d4438e546b8ede412aa34c3bf266a4f82921c58524854dde898889f0e75180e824836c883f180c20f527f8dea079c42e9377049a092401682d102320c2a1d9c3b324fd519ea0385dea8cb184430b92d28c431c542f344b9817e19dc1f0858d0ea622a43f0882b05330a6431084b8a28708e48a15463846609ac15e5461846607a2a2fc46b0d42517611d860e90ff21fc3f78318a8b70c948425459a3b20ad2a08c4672821132e06a848d0836132c05640f589f603d4094545780fe01e41358b7f004602daa2ac045027e1e2a936c1e924da07aaa29c0df2381514611c923906c9205e2df81ec882b19643544007806e205c3c580070829513e312863104ed21f611d887ca89b026c04c863aa8971a8484a5449859e00b2a23c02b03d55116201907482e705cc01651538292454aa21c70f22ed4876399921ca66f0e4499b5441a3b241bca1fc16d02d24302a1ec0dd018550ee155920921761a1aa1cc2a50d0950de22e843c852b19ac14a5435915a1d42a19c1df039950c60da87bf115550be26180bf1b413fc66d18ffb095a3fc2a16c6790bbd4b9609d92e4a857146c098542982960c9c0975427805210ea082c1070209508e0429422a82f0a3ca0b542580f601dc0dc5423819a029aa10c2670c75507e0de81fca83b00dc227908ca837121405354198cfe134aa0bc5cf040150562868536a2ab117c0ab915484ff021c06a915f280509d613a862b04fd504e23685408f6b04a43da8432a653009c105820d05ae4ca2a08c5bf0c15503e0ac8364a81b119c212540b81b6031202ac1e900aa07b2a04c461087549e61659278a80f100c22d8420a80b119429c540381aa12340535401810e029a9ffc15701b606e29fed30902614fee19883390dc14fe607b8130a7ef0ca418f86e0a7eb1c443b453f3847a0d9a97dc04925f54fc6009801b01014fbe008801901014fb617d82ef0dc14b7e3ca92dea7d701d403c8540a21b11a488653e9880a108a9f3c2ef03d90bf611e860a85e3047417882fd0dc1023e04780910c754f96234814d0a1a14e29f1c5bf08453b662338ed8a6f708ac9bd478d80661e3241ec44f01a21234042883d09994f861c783bf10f11e462038426815702ac3c88b9aa7bf03cc17181108153096405445bd8b7a421a3e5c14d0a1a04c20ffc7cb03fd4f7603c8077084a00ac0f653db8a2a040c098509d81fe42729ecc0250189076610b81bd03b14f4e11e82350b8947f622d91fc90fb03ac43e507588c641d29dac6f30de207b29d4c09321814e0631a9380983f013402792d69837306c6368ca105ca307a9c0c27d277e09ea838c68118bd1e6e60c814318c10c3633086cb076e1d1c31a85a90b5a09542b284270f364e0462d830d032e09ec5fc85dd18be1a8c269430d876e4e04629879b0cc21b2c2b28747183241c418682dd05ca)) (q (ReplayFast.packedGroup 6 0x17f4ab35615a37a543ab09c5410a4d58462e1940721bd49be273926ea70f08d4a279386ac1f07ec3fc87f10631559eab385e2ac1b19543789466ac174c2409b55fd8ca657f2b04c46b09a9581e12395faaa8307ecaa051e7a3ce476ab02c5ab0c0a339ab01c76f10f54b4e1eb8675048e4b4ab00c4e7145557fe37983b50e8d57f62fe86a6abf719dc23990daaaab11dcaaa55f98c6209eaafbc6530b8557d636f932308fe15729a4c41d081d1d2e8099049269105be0b784810ab91636339858d0e9557ce2f68882abe3196413d47f58732091432787f4a74714949d1852aabdf423c0ce55c7872e571aa63c1e92986531aaf6c17123b14c8e16a9322a67b4cf421484630d5157ae387858f182557a638786e0ab770f94add46c586a61be436254e3ab26538aaf3d4ef20161352af2c7790ec957660c4855c8ed31da4aec876ca4bf090c14e925eabc7139c2c7855cabc31be4aea55df807a00ec18555dd8de64cc2ad7d0ed2b5d576e14e9336a6bb1c3c9ae55d98cf61de2aebc11f0a4957561e695caaba71b543b65299853a4a62a33c67928cd436638992708b4f169c33881fb21b1519e2fe94670b854a0e0b285872506151aae8c1651ccd573e99e842908c61a92ae6c2cd02e2537230cc7270c31572e33a90aeab931c548ba489784560832440d31d11251f5e87f873a8d8b0e6c44b461f8736469c14e87d689b3136487046198c321b144409131114e4d2230cc61f0c31571e9bb8878ab8b193c1cf9200ab87119c9c655c18a4a148c274843cab7f08b415a55bd82e242d2addc70f0b1e1da297ac07925e952061d39480ab7343b41fc51058b1e4412adbc7110ecd56d62fe86a8ab67153c9b655b182e20f8c85a55af873e55caad6c3b1059a092ca20885d03ba44eaad5c3ad28f91fb63f68808ab5353648f655a7875a487aad2c105289a05da3f5c3530fd5568e1d795a1849651baacfc2cb02360d6c183559d8cfa177aacdc465085156661df838f06a62d8c9f05597906e213aacac2a52b292af61a98351157951ce1a99472ab2b19ac3435593807e00f42e55591878e0ff23f5c39b0fd554562d49590a9c7538ca8a5591a43a0b3427492712a2a05b40f091b2ab1f1c3c290558d87760fe2ac5c3c707f1562687b88492695561e06d80c2ab0b15c489f558384ea56060cb8302869f1bfc1a7557fa742477aabec09b236205daabdc17f1d7514a6152866b0a5155e6032802caaef0b2cab042618c9e482414e824304c2226aabac12d09d60422aaec1f322e948d6552955d246955ce1e29234aae31c5c8da556f87da4a5aab6c14b222155ae16995078cb2092c1d5950723b155a6459869f27a5559ea0385c28e170d44a3683f70bd20a6c354461387261c941de82c70e16184aab2d0d12ac718cc37050d1859e4342ab0c3b12395557ea2486e0aabb0f2c55251d5859a4752aadc3ed242155668959208aaaf11cc42355558cee211aaa9c04f00a2179aaa8c63904f1553ea9d88f6aa9b0a941fd4a5982ba151a503ca59053a281a550ca43053a2a82aa5c171291d55261e5924eaa8f05742a5554583860d0aaa1c1c30419550633285ef0df6174aa9fc3e324214cbe90490ed265d54f63208736aa77197c2e3553985a60f8c94b553781e60442a9ac65d0b8d4a3e16983e3251e4db2997c39f265d53061f194c0aa6705941e092a6aa630f041b647ff8ffe4a9a1b8c3bf048e0dc220fc6f5083d49061de9240aa5f139c37053d387621bd491288b303ce48f48e593d308ce09d4059907aa6470b5c01645e58e2a1792130c7d904c11fae32281d30bea4c8c2db86bd0fd554b625f8682a95b1784a5685e6a97b19942f794bca4b31f8441b82930d0a07cc92c552b83e60d2419f5529848e0a9499a836caa4f17a44595491859e5242a92c67d0e1a178241fc1271c2d0dce395883f108a2204898861f06e5358e77f8d63035a37eaa48c2492921548e314863904f954862039516aa3f0aac99b551d85560feaa8dc03d007209d23fec16508ea1ff480c55198cfa1782a8ad2f92a2a171293cd225116649e42039514aa2f4894459951588ce1082a89c02902ed54460c2830694df0f041e58a6ea47b1bd491e50698cae41a2a87d4070b8d54360a593f2aa171c4c8ba5021a04640848ec5509817e16146c15507830e09eaa82c07b00ea0ad2a81c0e3016d54060c0827ca9ff3ad472281a31bd153f611c82b4a9f7077413e54f99bee06b46af54f79ab237b40d68ed0a9eb03fca144405880a120aa79cec31bd606b46ab4d359b5a36fc0d68d34a9e3343467481ad19e948461d29210a9df01dc03a8364a9770d44a5d54eda4a2433c1c44be987360d4c7a84be397c617b45f4487f8b4e1c240fd887ea64718fc99154eba85204bc08d8306a9d308e41b254e788ca1092a72c66b0d09538e0f0802ca9c352d4a618420a9bf101421054dd87da0e12a6dc5c50b92116c201865d084153262f481cf0b892ace55994c9149d536602884390059535e117820c90a7214c43954d5829a04c2a69c23b05792ace155829d156553462f78be0a99f0d4c1a88ac0a6f3501c2e1846126f1533607582bca997103427854c9854a27e2a63c60d0b894de69bc860d0b85531629e814d02b20cf2a61d4b500fe119c0f485c4a9834d0c318900ca97f0f1c1e58a68a97b431c9a2946ca977) (q (ReplayFast.packedGroup 6 0x15f491fc3c3247d54663f28750923719d448d52bd88e2157291fc7510e9e187495e51cd848e555285dc5470d8648fa1b9c3730a992e8603c91cc90ab03c409d8854933b596c45248298cce1d4239bd0bb22f5152e261959485f759b437a86e30d8e2a4439b8b190dfe0d441e2882917760bec5a482c724f60e4cb0787ef11122ed418c951928d90bee37a86e32cda2a4439b8b1906a20c6c519948f05f605c45d5431bab5e482217dc6f5291e057418d8b6d0cc620a45dd9211074a092c39b8b1906a226744cc885d2b5a0bec2b887630eb63ea218dc6f515221cdc58c83c506a259b437f86e30d9a1b1c23a917b1132224c3f8882321ee0d3c2a585490a5a1b0c27085690636575c5d048298dea2a4439b8b19078a59b437f86e30d9e1d241e9867516925714ab78a328e6f1bd44148b490e6e2eeca9f8a33152259b437192b7873e482414e83cb21dd44ae40883fa8e6f1bd454883cd0dea2a4433a86f92d0659b43718736970f0e4c95b4829a2561bd44148165175520a637a8a912cda15845b68b87105243fc1c9901c970f49245c3512b8dea59b4548968306e30e4c1b8912b0e795a0e37a966d15221b8cb4188932d0a59f45a456858dea59b43278a33152254fc908948f17760eec0ae86f928622e1ab41c64f1466404cb418b492a7e57845dd5683a09219345b68617077e0e4c2b09019175554ae44c88231136218437d86e30d9e1b1c2e9952b0e395a0623082370c1d59fe44e88a2acfb0e4c39d51f9872647e2a56d1bd03c652b2b3dc3f50d0959e6ade875d2cef1b3c36683a702e20e2431c855caceb0d4495f83f8ace715f49105671aa0a442ab37c58f0a6d58feb1f884eacdb1bd43798bb8acd72f0c2fa8bb8a4430f3c91050458af64112b34c3532cc942ce85992930e9e210c35d962eaccf212c42490d3202658bc35d874ea5ab1bb496a477f8dd61dfab32c3cf202a4a7ab31c0e70579598695492e4a17742ecaca565f895a38e2b2ec3530dd21c72b2dd0ff2429596687f873ca9931aa435686550ee507260e4820aa2a3085c8a8535188ca00fc02580dd22854b2e37487e910464b2ca649350acaf0b6c1c55655828603cc086564986a2562aafdc39b1f253e362cc8f8cabb705748ea457f89c215fc8705165a936459490a512fa25e54a637283bd06a20e4c93d880b07f1499e078878ca25f54a43738351077a0f4c16386ff24ce2a645dd9649225e576c51d552986a20ef41e982c70dfe2a64afd9529231a583c5e287f917821fc44118319069e51b40f985e92a16594e2978ba8abf70f4c54c8247178e0d441de82c70e561bfc1c8838f0aca28ec5768b750ac659245d9912f177616943248b8d2bf615b425e9120a25f22cc2f485fd225e2f02b28d555171949ee1c9927aaab355648c250ada15a4dec2f0564987a62f1c3bb9648ac9f1b941a7888924f71fdc87f927b214159368f29194ac930eccb24538785624e1ab02c5a92c09577639695dca0d31cc48345317879a4c5a357c56f0d5d56d632995b48b131c0c2c4526f8e6249baa4bc2d5292d4a1e3259286a90b1dbca42511f875a447a9f3c1c727cd1f361a487cca19b1ccc866564b80ee183a390c5ed0e42476ab24c3d3178a547c51d563f90564922b07c2c72c1e4632acec6c71825545e23484d4a9b71c34ace5357a37a536a57dc5ef0bda2bea9a2c65b2b25495e2fe85c696c317d45b0934523f719a4261868290d711cc43547e3905a1f8a8cbd21526ae465a83ec0b504e9147e397870f0dc214ac83e814d0a3d471620885e9238944de3fb8881848e0db242bc39323f61cea1e9c3d30afa44da390c8572c690f4eb1f88a50fee46141e990d30ac6495c51843d3ac7e198445290d3114e1fc41e987490dfe0b1cb2485632bfe15943bb88810d6a1b9c1a8831b023e1c845b6962f17551c8645290d3114e208c45992252a2e17a434f9407003e101c39093d30a5a1b54293949d0a5e58bc5b4549d8a5e2e7a440c8a7104658fcb2485630e921984aff87770dfe52744408351069e51b42f487f107a60b1c18c81f32c962eac8ed852f175a542c5cf4881916617a434f871d06922202b24d6492c9722943fb90d324ad5926b2483d306a222b44088ae3071e0fe2b24c5632c7d591e2f4950aac8b092410544238806108a942c7f721a64a12b21c127174d59062978ba6ac7f1d243b983d306d20c3c1f4830f06a23e6c771963da9de415ab1dc6bf227d58e62618686ac6f13143218686ab6b19e4ada5285a50a1532aabc64d2aad51a62d2864928d158ae5df9197152d51a63958675048e211a9a8c6e928d12d863739350959f130c2628b608b07131456744d9ac56160c26c55678cf2559ab1ac6e70c9216da1d9c661076558ce297859aac630d4418d562f8ade44fa988c4c5262158b635f854aa93b0e341e9949d06a2124ab15c6730b061d4a2c4c6730b121d4ab13c6752c4d58a6314862f0d4d09b6131826d0c75589e3398a888bc719e42f156258bfe1c4c33c84370bbd4d4e12593528267051c099562384960ad2a71c6530dea538ab10d465240149be2d5926eac3f19e438985fd0bbd585600d9614ac3b040409b561b8cb21a9aafec6792bf922060f395828e6f220439b55198bd207cca8c56198492205ab0bd4d90bcd5856033811ca3db17f433c865323da58548ba55678ca6) (ReplayFast.packedGroup 6 0x1b8c32387792902140454a8571242a226c44990f7037e2e22280d2150bea226c44c88371046505ca4c8a648923044c04f82fb0de62a3c5d78bb1293e1de4a408b168227027c17d86f30dc619ec0898bb1132e265454783cb060228c432c95ad16d6485444d831d905649245c24301a41243b48874113813e19ec1d382fb0de6044c4d589af063a2e9c180863d0c92192c5b995ad14710c762b886fd258214bc901884d109620e486985010a8e2c7c0ae92aa8603027c3798a9707961ca417d85a506022c7ca9f888d14710c0604f86f3152e1b1c1e589af13561ca433d82fb0b4a1b2c364830f06a20c045c5862314721964a47906f289a56b40b48483005656a2180cbbf23ce58aa17fd215113a1e042b89202837f1ca423b95550f7e1522089c113013e15c417d9215112643dc1d381bf2a7e4aac0ae854908ee29f494e8a26837f027c33d8571074e0beca4a81c1037e29920e0c09f05f6485444f8811113a1e0444c88230dc60d44a3685e90cf656442cf829b09761ab4354875d0c5643f2089c09f0cf615c417d9215113e204444e87811132208c33f86e326da044c47688e914ca4d2c1a8946d0b3e14cc29a958b2b2217e41cf80d7055d044e04f867b0ae20e9c9b6949505f6044c0dfc937253a283432c948f2b5a05749198b0c8227027c2b886f30d8e1da41dd82fb242a224c3dd889910461b8c3668351232e51b41a7831b0bd214b42978113146a2e8ca47852502ba4522089c6ff05f6485444c87f10c8e1b8c36686c722ea07cc18c831d0d86047c84c8525170502ee05f94a4813f02ec04f8b7505f61bcc5e386470e4a0bfc2d281130762485444d916b2936073c42e856115320904b288bb2822702ec51d86e301761bcc5e38113013e2dd417d856117662a6432387250b4a4824b28889a8227090c54c409f8176027c25e8b8c81431bf4851409f85f61b8c05d86f3178e45ec44d88250c8e027c2488b8c813f0bec05d86f3178e191c17f86e322f6226c8b585b5082658d4449904916c212144d989b105ba2d9c2b38543037e027c0e083010762062451d87730142397c0898dc683833d7c7b3869d1ec9027e04f81cf071a097413a8a3a837f121437985670ee61bd45bb945f05f602ec3798bc705fe1b8c8bd889b22d658d43678b391f960654781411381e6044c3d087b70ef6059c0e081bf07820e4c1b64b7785f602ec3798bc705fe1b8c8bd889b22d658d43678b77032a3bda5bbcfc11673097459c8a3a96cf027c17f82fb0dc602ec3798bc722f6226c8b59635039e0a6c12c8a3b076209d25b0c0bb0de62f1c5e282fb0c8e1b8c5c68669244221d487f917a94f71cacb034253838a094a512c3eb068116860cd84a685ff0bec2fa80bb178a02ec17d85a105fe29ec21b841508ea191c39285a5242a226c44990f716c216142a4815d02ca2d44a478a2496c302ec5c644378bda2f0217fc2fb0bda02ec5e080bb0de62ecc3b985a114f6105405d924711361bd436386790bd2177c60a917505f61b3c21b8ba90a6e14bc7f385b31e560bfc83c8fc5167357b41c98b50886f19e432387250bd2169421b8b8d08e62ce432c8a25944a28ea59cc6a50d4e03ac26a4a7b817615845d982fb017617a42d08a7b0bda2f0433c8b390cae1a945c684bb0ada57cc2cf4b398de61dca53dc2fb0bea02ec5e24a25a09a2a622d0c0bb0de62f1a243c57b1731105605d841529662ce417d86f31702191c3b983c107261cf444d87e114f60fac1238fb1076228945bb8b66882b583ca5982fb166e596c20a8b6b242a059444990f7090d1056b2d94b3166e583c17d86470cfa1b8c95e8b690dfa14bc5af8b6116e20f041c9873d21fe202c425888907f6168438d829b097617a420a8a1f053a29d295ec6cd29662cdc17d960f0c8e16942c78b5f21b71c941c9873d112629d41b882470cee057495e90daacb715ec5af560f8de62dcaaedc0c71ac152ce3798b73296602ec5ba54b38dc652cc5b595db2b7957ce44a9214abb70f8c53a8b0d06a20c6ca96d54b143d52ce33e82fb0dc61b2ca5983e314ea2c341a8949f06362dc490a8a1f11261964837948f21ee11c40ae85490b0a2d7aa59c7890ad2485444990f7090e057485a4487890e15222e8c5ed0ba12a062c38a80a4c3199c37c889b1132224c41b882320261a1438e83f3133548862fa952c817715f405d49ad906e59ea4d4c5f90442526a450c6f9296512e633c950b0bbe07cc25c488d8c462e2a3dfc2412bb5121e23b8b5e81771efc44686f3152e4a04456881111561e0445487e122d60f8433a89a9135a1be417d85a50dc6488498b859f0a6614d4930948f1472192c12188a1053a407c05f80bb07fa1c641aa85b5090e453a930c6f3111a2a5c1f086f902ba50c45c5488d8df20bec3718647079e49ca25cc42b09711efe3df83df114a43fc1e982fb0de648545a747bfa40a229487f82fb242a481445587bf114e208c454883705f61bd43798b4f24c257cc5df888d0cf22f0cb358b8b0c7e47ea446c6f90de61b1c44685e90bc2177c0f9842b09722e2a446c3d90de62c7c37c86e30e3a0d24b0781f3111a02fc5c5560f8de61b3c3638343023e440c5c555f3a40a22a445388230de62c7c430874905f61b3c36395f323b607cc1a49158a4c31bcc54b4201a4c20802902c6f92409575e1c99194ab5f))))) (q (q (q (ReplayFast.packedGroup 6 0x44d418389d30c6a16a431385af2286062c3bd51439952326c1fa8cb2a26b293c31685a90c4e16bc5f283b10ef62f9a887c5a90b5e00f4119914d03d514462d585ad0a2210fa634cc690b66321286fc5530b29274e4e990df21461dcc887814918cd443e8858c66a1bf293c2f490db8c4e18b45f35003874245fa4e9c5e90c4e293c31689d317cf1dcc35349d397ce1dcc4e985ab21b6293c2f486270c5a1a9407582390c6a16a48878cb5073a0e4c86f9003064e43f42f68b4aa21f2f9463c85b3199643b6231938ca1bf310c52785e90c4e18b435286d10db61b742d485ab0d960e341ce900306b6577c040846908ba33842938cd709f62ea24e9ca4f0bd2189c31687730d4a08e42d485ab0b5e2f844e98cd70b9e083464649d38b52274c4e880eb04721b4436e86d70b561b2c22e914b22864e648dc50db8bda277286bd187232942eea1f838897cf16a42d58be70bda2fb2851c5ab0b5e422c96b5097a7363122826c6350c4e09e415890dc872b0e546374cab97ce074c5284a4f8eee16a42d58605209a293a64ecc79193a09646034c2998f232ac1718c28a0fb16a42d5807900ee1822838c17f0711413667385f50b5216aca684befa8820faa0c5c27b03162fae6298c5107ea31325f2c5a90b5e09a45adc23303d52c0e63290711899293e5278b0317de2d6c2d48be50b562fac31385ed212e1ddc8124a4f97de2d6c826877505ba16a45f285af061a293c0f7839b03a60ebc637504d8b5216ac8264bef8b5216ac5f7904d8c0a41325f7d07d0eea0b745f785a917ca16bc1868a4f03de074c3a28c6ea0fb2c0c83e90a3209a0ed43ba504d8b522f942d5904d17d5428e2d485ab0c09425e3b89604a0fb2fbc2d48be50b562fac2f6860519652fbe1c88393149e0c345f7505181fe4ea2826c5ed19cd40fe9f5846909b540f6235874ca0072bf42f68b009fef18ac31886a6930b027caef89849fcf00ac104843c9ebf0a7415589009e574c8c81f4ba38c9a1b942f7935522f52e666d084b31fdd2e3e8018ff7095a36a25c0cfeb1e96173c306900096ef1c3c27389f496cf19f4386955296c3019c035853c96733bfc2e78eec935b1b9432086670df22ce44d683ef07e24d1a4d6cb390dca190433386f913364b0c4d688a89673190437292610e7929f638283c9230527d602680510a5526ce4c48987005926c62cc8eda87c30f84a18499581ee498a4bcc12f2c2525de0b890228fab578c317935c8c3b052c0d94297a7c21f548d34291852e187414846b18cea1ac249bc35f1f35220e87190c5110523b622e843e91d317a444847078d6e1ce22eac7070ba9223604f87310c661204aaf48858e62558c2ae486b813e1cc4273858f0e1e5594af14737897e1cda426c5a50c8e435c8ca4839871e4b4a3a6c5ab0b52182a358c74d0d621adc96846b1a15e1ac43a647fb8c821ce23dfc6552bfd1eee42188ab108a44c491f45e18bce178420494088eff027c8de820b045e0c123bdc23703d51d4e33a910f06022024358931c8deb0c14379c22f25691b2604f830b060e08d491845a784860a742d34547a1ee404c2a485470c361aec3a9466f84b22fe22eac66f0ba919261e38ad48c070f14a38408d811a00b22fcd2190a9117de32389f48b731cc4a97449187220db220ac67f0eed104e36186bb0d6a0e4c1e18371a8ca5884301873886af027c01e803b06110bfe04f931b02324b3482042fb97962e3a164c09f00e200f401d806f29710a8e2f396810bc10a662fe90df26ae17820e0c65f27a506de33d83e526b9058633b80bf0af60a620afc04722a102ee39581c0813f124417d809f242a22743c0889321ee02ec2b8815f05fe4d2c5a2852d167629b444987bb113620ac36686c7079602fc0db415f8ae2059485d409f85f612442fc86c92bae22743c0809f170a41145b5409f8d9217e4248889b1126227c8b590491022027c5af839307820fec1fc834906aa0d5c53e829b0bf20f04248839312f225dc17d86470dc6091c1b8830105460db40af8161144e0b241d89583039e526c2dc85f70825027e44c882311261b242fc849105f6191c04f85a50dc61b343248a7b21b610545b7858f0bda02845b446498af6192453a46c98bf2124417d86e30ac22e142bd83930782465444d889f22d620441fc83fb053647e438c949b039e1b2451883b120f91b2617d84910bf20e4c8ca83c1113e20441fd829d151d17e624880bb05f62d1c59d857b0bf2192632384bd0efd188e1c9964e8bf3158459b454d8eba38fa209c413207907062c2816508ee47343fd884103822212248c6f317161bcc05d8b4f05f6124454b4501872246148b9958a892315ec3958247017e19dc2488b73037e15845d841bf87aa15ec0df44918b4a192443591a283831b0c2a641bf82ca11dc82887bd21a61fdc2a686c3212d044e1bf925081771244089809f0de656c4b3b856901762a5454b81c114c902ee04f81132cf21b3c1d394a32cee163cade95b10de606fc58f80bb171506fe17d809f074e044cb3c95b10d9e57b4b3b81bf0ad2070494e8a0c8923044c04f82fb0bea1b8cb3c95b10a0212420dfc2b7226a28dca4f8a0c81770d44b2180ba82271bd43798113037e2f0cb3587790923027c3798a970cd60bec31f86e329022c7c37f82a506a24d1a0dfc4910226027c17d85a50de6) (ReplayFast.packedGroup 6 0x498c1824afd83160a4c2d48b2b15fa0e348ca889b22d6526c0e78199031616a459584370dba1b2c9c1902f15812bf60c58293128e25246598acd872640e45854aad831616a459584370c6a1b7431386cb04ee0c145089003158129762d585af045a083a4fcc157221524be57e8c5091ab30ac0cf8c08812700ec2d785ad012603e40164293852624bc5668c0b074e27e42d48aad086e16bc0f788d514b9302e56683ab125d2b361498acd156a16a455686eb031624bc21b83e714e2328c1a58a5d2ab20ec44fc4acd925e0ed421b8acd194624bc0c591e8960341f4a694acd8316533a525c5ab0b5e08c4107492f925e32b421b8ca1159a2c04525918f2071292e0c5843714963284566892d2071292e36e8ca10b561b2c5254b0183160fa2566c04d009e30d2497c4370b522c04566801b00ce4674497811d18352b365808a1d98160c3450e892d14160e4481c8acc943b0e6c1c788d320722872605cc0b13c62c141c7903916b9302e1ce917297db19943424be1985e31042e78c3896031b74149863516020e245f0839314e12f8621b86dd0d960c1c1828be1061a2f9c0c78bea97c30a4c55a4b018d9610dc36e951095fb4e146254a4b860a0c1c82a899518690a4e0c585ab0b5e084c14983e7190607ec9308afd195a0e4c1c88bed061a292a57ec5ab0b5e062c109829307ce320c0fd843719460d2c5808afd076a2fb257ec5ab031616bc109829307ce320c2d481fb17c251fc93042938c6a1b746058c8107122f9414981fb0b5616a45f086dd0c6a0e2421b83a723b22c0452588d58696074c63642938dba18d46408389071a302c14d85ab0b5e062c10984370b5231f41a583af074e47645058b0115fa2c141218671052623543ef4c818b5616bc0c58213247e062c2d591a303f6276ca1f4c0b8316320495d83ed18ae32449b7828718154aee0c586350dba0fb41c54c818b5616bc0c58213247d30d661a83151901498e5f38c9aa4c32d2c0fd8a70999b49846665251a4a23172930ccdb0b9e3222928cc4b0b9e3192924c485084d486690c8ce6a47f0fb4641522188a611646624c738b5616b421e4a4f998216cc6394437886e293a8b9c92d073e0e4c8b95219991a173c66b518582b20d9403f8540949f4614527807720ae3192901c30d0ee546165279185149e339c0c586dd0b5216bc365830d03d61d1495a51e796a247368978b20a34725244ee81fb1215461e6738ccb0b6631e285dd09718c940e631a86dd2175293e2d5818b047a16a481c860a8317062c31386cb149e1d1c840c19518cd3016236941300f61d32527c437149e30142d4818b061a16bc3bd86350dba1d14840818f030a314c1c48a3b07222d42840c6dd0d960c2c9ce8c1b15d9301664d818b180a0a7454c4c05861a28ea527c43703160c345278be721021a7c51d8c77180a16a45dd81d315d9301663b86dd0d960ed4659830b04ba065c6025081886e42028a6c46d19a142062d4862703160c342d595ff17762f0451d8aed0df64c82826c23d2079334611d874c97cf16a42d78b5a886f2f9c2d5843697cf16a45dd49d386a650ea46ad0ff2329062e0c58bc6872b0e3c5ae418b872a062c4e98a4f11aa41324aec39d07262b3246ac5a90b56257411e939d0c1640f495d806b11aa3344316862722992576316862712ba08e45f3495d82a218d436e92bb06ce32cc1c988d512ba06041c448d5807218d436e90810712235405781192181413682689d3230b1dcc67351738c5a18cc36e8627159a24bca208a0aa09b0e540cd818b072a293c11e862d0dba16a431385af0d964e7481e830b16fe4532658cbff195e12346584cd1a78e32d246ac393073e28721cac8d503160e541ac89d30b5216ac668877319ce119c3054cd18ee623541ca818b06b2274c668903d19cd33463198627094e33746038cd119950e560c589d3149e1b4431a86dd0c4e337c9ce839504f24134888814b07d60d1a1cac3b9072a20cc659514d8ee61aaa668c48d16e9235646a8255031618d436e8cd1071205a40b6914d22e653f45fc8c5304b631328b9c16902da453482b818aa29b16bc2d6806d2af133460c586350dba33440be838b064e415c036806522e533460c583a713a6461246ac18b13a618d436e8cd107560e9c46a88d3229a0e2c1939173230b4e7463251738da21b6c36e86d70d9606348db907181b6415a668ccd10dba18d48384cd18dba18d41c4818b13a6189c6328cd104fa453646a88d3287d33462d485ab007a50fc03582fc97df0a1c625418b97de45345f5819b03162fbc8a691510c6a189c13c8cd10cdf19bc6264cd18dba1b2c1848cd1141545460cc8bea8cdf19bc624514d97de274c5278c650d3e319a8a1c22d21b92fbe2d585af17de422c8a143958b5229441ca8b04a2872fbc073818b183e274c52786d10c5a18cc31a86dd0c4e0cfc8a1914d07d60ad49e19440a29b039c0be9149a8b20faa8a1c3bb0c6a1b742d48071056208ec1f5943f071247540c6938314162bf45828a5d0dd60c0289ac2310419436e1c583b897df1dcc52786d10c5a1b7431386ab01d22fbc1a18cab829206e25f7c62d0b52189c2d586ab0d4e11ac118860a872b2d7465583948317293c0c593bf271e436a0c5c03d183e1b4431686330dba16a431385af031608cc0f590dd17de0cfa0c5c6dd0d96)) (q (ReplayFast.packedGroup 6 0xb74183811101e60624623451183fa042c50e8c93008632940a080330b5216bc843938f03de32146648255271500160c88cc3155a10b43d383e7009a07f46528141006616a42d7851119260014638803d20a2311c079811105ba0b84843938f03de32bc6428cc904aa09c45808c010f2a2842002c42d0f4e1444649819119862ab41f3804d03fa32940a0803305c64f7c0888c47000a0034828878700721f14600825903a914460fe8ca50216287463893df2386311a216c1911582064466183e703fa32940a08033211a011c642842d00fe4372216c0330322330c1f381fd194a0504846804918e633021f3c44508aa11242888cc4832307f46528141021600cc36e86cb0f9e252462380f303220b741848111143a1e9c649842d181a010c067908d18b603a40dc815702920f9a216c1fd02161b74365819106120c1c2d485af01be316c0dc83b100f607aa0c8cc5b03fa329457e8b2d18e2252462380f303fa32940a0842d02221e9c3cc8c930322300412c8a108323324c0fe8ca503222caa596c949188e03cc0fe8ca5028210b408887a70f32042c2d485af143a07bc6498255142230041388b2b87ea32ba508c08701a60292216c949188e07f465287cf0282042c01985a90b5616bc2d682e305c231c46578a1d03da4e3c0f78271192601fc66482551802034c9e0879725f610b24a4c17f18b51f3e2d485ab042a08a41128cc919261a84235860883fb07f462d4437810a02920fec94919261f3c21b81fd0f2a05f40bd8caf1802096c0698a1092931f3c4a48c0102f6316a4a4c43703fa1e545968b2b181a02144a480a496572cac596c43701d61f3c06691c118192c2e657817d18b52846052808528a630324a4c25512911f3e62d81fd0f2a311c3e78c0114224b246494a1181a628449e04949847203ac15e86a319951f3e6238c5b0f9e324c585894901e607f43d1811105ba0b9466f8c709617055421b80e5007207f43e281430276331461b846920d6454c642823518e20644657825727911f3e21b803901e607f43d182390f9e04440a1813b198a30dc23491528f9f16bc2d48b7f18e20b944a4443798b61f3c64981fd15821e5421b8a11278205fc6234a118b5216bc12a8259259a31c23e7c1fd0f8a1f3c6428ac10f2a2cb46068a111802021462d80a504aa2f9c5858c70965b2b04595cb2d1656316a596c04b047207f43ca85a90b5e00f466f81eb16fe0b7412a8c0125be4f0409d8c4720a230da595c1fd0f8a1f3c6428c7103263004585c195195e09749e44ac199862ab606a8c011423064c62d41fd83fa1f3e11790dc885b10f466043e7888a1b4436e86d70b561b2c662844b272a0f9a0fec1fd2c7a316a0fecc850f9e1b4431685a90b5e0c3c216832714221db46658aad1992087456081fd037a31c411a920303d52b3606a8786958332e4368862d0eda0f340c54aad998e32e43688ccb190a1b6c2d485ab20b20bf49e38cc308c211b46498cc10a42331414284f7095629fa508c32719720c3c3e785a90b5628440a18c5b198a45543e58cc100422ab4664846d05f92ab69af940b181928461938cb9061e1f3c01985a90b5e2b045088acd19922ab45808b2b037a31c401e8cdf046a07ac17a9211195e2cb460680cf019a2c2a596c04d0b5616b48288c4706d62d2c2e78cc10a36110a595d30f018e3032566cac1064e32e40a5804d061e011c3e7823d165631c40de930f03fa303414280c51926004404593ef180211145668786965708f42d485af007a020481e844519861e1c06a80d7161730045bf8c929423086410e8c9314223322560c14b009a16a42d580791582085c10c821d18e2324c664910f23b92b060658079008e16a42d58787155a0bf4664442d861e321402387cf0f5e00cc36886dd0dae16ac3658c37027603c409484f31616324c10c8b2d165601e40658ac123721e1c6068cc1050e10b495c4b2d827603c409484f30da21b7436b85ab0d9601f40ac91b9198a4b1c6604ac18da21b7436b85ab0d9601e406580df23722b043c34b2b8372316a585d2c918b52c06023821d0f0d2bf65088cc90e3227e46624acd81aa03346618c0d009621f2560ccc308923302556c44524421134288c5111981287636e86cb17ca0c1c9df410d81e20432508c5a90b564f1c6654949832232ba21bc19318010f9e8dc8cc085270f2452f418b85260f1c0c58a6b07960a4e1f3829318ce065465a429387ce062c14989471292189c365838d0e8e2b3459943e7831616ac1498b2d0b522cac1f385e9143a0e3457e8b330c8e465444d8837086e0a6c34f8bed166110de31a8627031616a41498b2b15fa2ccc1f385e9143a0e348ca889b22d6526c0e79147031616a41498b2b15fa2ccc1f385e9143a0e348ca889b22d6526c0e784370dba1b2c5088aad250e2b04184818d22a12bf61f3830d0526062c5088a1d0bd216ac59685a916561bec9908c0a955b1a7c5804a1d87ce062c14989490b522cac21b86dd0b5e1b2c5568b33061a28443bd8305158228748bf4aad8bd2062c2d58b2d0b522cac3759165039e2ab414d869f1662199485e43e7831616ac1498b2d0b522cac2f6818b052616a45958cbd15fa2ccc1868a1116160f9c63b81d318170ed456043e7861a16a42d781ef07520f9a585c4371952062c14989490dba1b2c6598a1d07ea) (ReplayFast.packedGroup 6 0x91c358465d9666027c4b2865d13321bac475839f053a0f343fa90d712a20d2416683569667246481a8893202657844754b318ca62cb2597d5cb215e19cc4714b2d807a00fc92b4b2b83f629f2460c6570cb22302594d1090fcb1f94a9e4b1ba092404cad74b0b91a2116c4644b03807600f4a8d830305360d2486b465d807a00fc32e85ca8d0b199c34247bb8ade1eecb174aff8cce431a476c04511d92bf632985c695830e9c0ff4aad924217d449349c78bde271a52ec6530b95293e12d8f0e928f190439e4943834e067c6fc493b9ac2068c69e41ff83fe5252497c35106a6243246ace4b179237ba467c57726b5208638792c48f9f255422d89588f9b24ec22d89428f6b191c32788c88593251c164912f059a256a24fc717013e0b2c2dc445b8de24d12211c3b503ff027c16595de83fb116c21140a3a61a127c9ef408d879e0f04538405981a2507202bc2d7021100360068197001a061c00686db0dba042402b805900b7235462240598326003202bc0390b5e16b40fe400d80ae001431a8627149e034c4678ac1155a02340068c95189a30c464c84fb031e065460e827b01e24c0c0518a2e801b2b044678aad011a293c06680cb000a10442d485ab0f8a1f34006830f14ba415c6158c0918c231949288c5d09f62f3484b91c117ca4e9c0ce400da2861f3456087c5119e2ab4046805700b6016406580050f9e415c6308c4b24a2317420084fb08661ed4410800d03fd1f3e3e680cb20ae30aa3e6cac10f8a233c3e693b9214629743e28aad011a24bc0c787ce925f063c50e47cda146297449787cd22152ab636886db155a149a3e6d0a314ba1f1403e814f272a287404687cf15fa1b742d486cb1882305c6168c3315ba1f3257ecafd19160c546544afd824e4e5a3e7c6dd0d960c242d485ab16322c6c55c87cf27052b0652780d301aa032c36e86cb18be30ec64b91431912415c65390a3062a06e40a78c25143a0c2463a82e31571233e5608a4f01aa317c0ab88ce9583032c4f98ac095bb001420885b318d24dfc18a8c2c958311a452780d30196313426d86a318cd2ab622e9394949f2fd45fc8a4f02fe2fda527c0cb033e031c5f948cf819606e23e7c0050822293c2e78c688f8f16ac2d694368f8b11ac3e7410b8b5216ac085479d8d3a136a3c5d2a928011a06226908c884f16a42d78c7b16fe45f217bd1f107d102ae0248047190d02a6351877881271d143bc408b8b564f2c2f685f515fd00163e2879d000a16a42d68c09281a43b46328aad1892088c01a804b007e16ac2d78c5f08ae1e2ca3c8c610156313456080d701261f1ca2a8c2b01ee4304045866f015208bc9e240a998962e6c16e908e8127024c62287970b5216b49d6842717f2121404380a88157317c05580d517f2022c88b40ab955a450c06e878b012602ac8218bf88157312c0238c4518ca317c22b8c49044600d42d485ad010e02ac3c387952836109a055cc45010e312ca3c8c61028a04fc6288c2b0d02121484782dd05ee02ac12e8c528f17319462f845718324b645fc80d50f16233c0a0814318a24d4463048cf955a31248a18c4b008e319411180350b5216b43c387952386311492494008f17317c96c8bf901aa30646328457155a31241118035009600fc31686350c4e2c0c354866f04f2233c3c59051185604ec2d485ad249240ea3c5c8cf17f2306462293c10f2e1e2c0a1947918c12b069db8c50955b31945568c5128f21c646304aad98ca43b462f85a90b5e16b411a8cdf274e07ac16e8c1928f231840a193ad0066095422b8bf901aa4b7c58090dd1895292e11e907a900b18b42d486270b56181466886aa8f3b00143ce87c5100925261d881ea9273192c1cc911a900b16ac8448c5d095a20123cec0050b521e743e28c1518b91e76002879d100a063cae190ed19b611342158c250dba16ac2d786cb1272422c66692c9194e287463a830905c62b7249cc03319b6010c05c8c971822089ca3c8cd902861e2c3cb85a90b5a109c24284a32846300a476c13b24cd1f3e2d485ab0f9d20168768c5e8f9f1a84894479d800a11243e295c3097603442d485ad271a109c24284a317f20214053879d100a133433f92f516051f160028ba127191a062d485ad084d14463ae859489130c5449c442d987e10b427b84f9187110b666784ff18790f9e0a481b285131b4436d8281809a014429341fd809649a20eac4692779064607b87ca82171a7430240938096024a046c5ab0b5a23b2002c0051846063c62d4005800a07f4652810b044a08846498a1d18e100160c881fd194a05040028c3701e20754600828102222b04046428183fa32942d485af05ba0b8c1708c71195e09c40f741d5800a30dc07880450322330c0fe8ca50282042c0198bf10c5a16a431385af01aa023408882dd05c60b846388a1d210e4e3c0f78c93190a4b5c66493b30d52095418683150d0240ec59482af165e12241448281109902360788045198607f46528141006616ac2d687a10f4e1eb4846844527661124660843f09e604a4187831514963212002c191198607f46528141006601341f3842d0f4e2ab40028c0d00861e1c3e2851118e20b8c9ef8111188e03bc00681d5011a300412e8b0a811b16bc2d68039011914460c88cc3155a0f9c0fe8ca502820014606842d0f4e042c36e86cb0a22))) (q (q (ReplayFast.packedGroup 6 0x41249f0895b05d20a6c1e590d68b6b018c0c589e313b61bec38e87d711110ba601c803d2325074601e803f15f900be038806f06ce157c1ce86ed0cfe01c403983530dde16c432391951136226444f916b0fd2208c40887cf0bd2182c38e9287293616d439186bd03a2114417481430fea1a741fc83ff00de01b40178011018a06e46ab91bb00860a2c15747f5a32a227c408958d22711f3e1a986ef00de01b40dc8e888ddf00f401f86ef15fa0d4c1ce87cf11ee01bc0368013002203140dc83cb1d760fe43ae880b29e61fdc09793e107c625523e7c8f700da004406291f513011bbe47586ed06a619fc037806d0072004401f80c503720f2c75e8ec71a020c046ab869d017e20f475f455f831626aa22dc03d04aa0a740e991791e0d07fe03189090bd217b4a9288fc83171bbc038855f03fe01bc1b3818b08b51bbe2af81ff1231183e7b38d2104ba3c4a22dc3530fea3e4a0c5c55f0316116c39a806f00da00e401e807100e61dbc0ff860f05760d9c13a86ef161622d445c88cd06a60a942fa8f588ddf157c038818b00e6116c3b7860f00da0aec0ff8f5f0dde01bc1b38be915591bbe01c803d1e22347c12e8f648abf0ed42af46b19ebe0a9445a455f875e157c3a286ef0ac61ac2377c07308b601c4305806f06ce1cd43e7891116960d4c42646b18aca1d14039845b00e2157c305838d076e45e4037806d037201c41b3845b00e6135435683c10ddd157e3a2818b0cfa0ebc038806f06ce0e3422d806d00e644e41dd81b90d622304882855f0c1e1bbe37788f711ae24042fa83531f5523060c5845b002e01cc2af843b23e51ac6037806d037201c41b386b1122121e623a91268abf062c89c83bb0cfa0ebc038806f06ce0e3400980110abe44140bb887911ae237c47883532ba121e6008806d018a21e448891f7129521e6037806d03721bbe3779123037e412448a880920551bbe48e86b186a63b1a2afc65500da062c358920b0cfa1c4400b80730b2210ec2af85e709aa1aac1db95be8d630ebc0c5845b002a01c4039820b0d621c34a92860f07ca2162358c3af00e201bc1b3838d0316116c39a80730c161ac432a876f0cf61a9c14d892f10f21bbc3e7891112622d2c2f6916e8ddf24bc377943b121921e6039845b00e2182c47b88fd109b17b47d546ef877a4cd48c646b180e201bc1b38745134a24bc039845b00e2182c7d586b1138d108e169834685931bbc93a4297848e091445a418b80c6116c4e8818b11a60a5c21181d305910a5e031818b11a6116c4e88909076a0ebc496829712b5108e03189090316234c14e9179007a3c241cd82c983fe24b20c5c063059224240c5806d007200f40388661076e546ca91829b05761a4483781ff12b6274c49642c980c6116c4e8806f007a01c4164892d06ce0d4c3fa8f171f26074c1db88d28593018c21182c88f9b07ec2ea46b18bea17b44ea465d8caa19ec3534063909a01b4038865d05761ac422d88eb00c600f498b87cd0f9e432446486c510f224823e6c8eb262e1ac422d806307a651cc3e68423124121e61d481fe909b19744d246b180c619744ef88eb054a213403188790d62234437c80630cba277c4758675262e1b14aea89cd125222a404f883710b51ac6031806f00e2546c3588959074a24a41b383531eb521e632e806d00e20aea42dc03d007e564c2e4863d294d213632e87490ee120e604f90408feb00ec01e8f1705ca37223f2c2c325a5197647586f92baa22a43f087e50cba0a7412187f5071a07fcaa489148feb23ac1e6865d0df2575414e912b11591f9632e86c511d5197647580630cba1f9432a87f5118a4f0c12589508feb197447581ff0fea22e416186f910711fd603188eb0cba1f9432a951b007200f4a9181ff08b600fc3fa89210df25754454884d0d46129c489946908e62452426c65d2a360a6c47583d70cea018c3f281ff0fea1be4aea88a90fc2429c0f983d3121a01bc88883690caa1d243a386c70d9e45623fac29b13a623aa3f2c8d12a36196414d93c303fe092c49489d312b11976031865d11a219641c688eb00c600e401e86f90d62256412583a504f224a41e695d505360d4c8a246b18df20e34475806325a60b0c1d889288cbb0edc47583cd076a22e41c686f92baa22943fb8879075e22fa2e5c03d007e54d2245c06d007200f4038866304960aec13c406391d60f3403186e50fca266a130c39307ae1fd2031c9a50cba193401e803f0d62018c46082610ca6171c596891911d623142e585e913420e8481a86f90cea48041dd83dd2a5624d2130c8eb0d62231403188c113320e7c12186750cba1c9c8ca884d113645ac130848b205a2462031c6b10cba12140318ac111d623144cc893912a1018e03180130022005ca7146b1807600f442d809f0d620e9482046b190b600fc91286590cba193459986b111be255433a83cd0dd62cba358c65d0c9a46241d8803f244a4f0c58182410d6223da599c39312a1216e32e864d10b623ac4608b870cb22ccc1c693c304960e744884b33918223ac33a885b0cba1934597c6f924012306376891890b70f0c32c83cd10b6237a32ec65d1666269446083cd11d52306460803d007e2cbc32389190dda26642e38b2d0bd2268437c90e3114e208c1a9871c965f246437686f9242e2cba599c65d118a25961d881fe8feb) (ReplayFast.packedGroup 6 0x19f410648dba76a1d1a46bc01108d244ca469cd65035637f214cc679053110ae0aa842a82bf0b344c24035806a057a17fc02705fd23462b79666919b15bc85948c98dfe58c239bc63f0e6d05ce04c817280b3010c02c45e18c5e1782005c6e70015231604f905a918304ec98348bf81e64f5245cc217283d20862c788208cbb1dbc32e42d785ae55d245ac09f2b3d216e04f922e909b027c90e483d813e4c6a415c09f26650c1604f83048617027c1854307813e0c1a37bc09f0ded20a62c78b768feb027c97047eb87aa55323edc09f29d51f3e1d395cc8f6b194cab447378cca4452391c09f29411bbe27992ea8d7b1bb4ae346b18ca6519a053c6e90fd50056373948c80171be4a434007802211b411d9156800712340038797014e000c00580148b7b027c2de45cb865647822e4cee31e0206c46b2456ba1fe1fdc16193130c2e0db22afc7132aa5152e0d58df489af1b1c3668526897f38c42568e36896b019c03281b882e700441278172837b06f40514309813e0c22215d29b0371106604f908e86af052c9ed92dd025e04d428e930885d318048c5429784b62842141c401088e10620ffc23505f24dac97f41d1806203343be418b8e2e165429040b1867a49f41a040738afa2a1c4144071806600c4676406f898a46fc2b590f7109258ca036c245072254c2031c39126560d4c5b1403f85820d34164403d8cc6093405882788077198413a827b038a07b201ccd571d360a1c755402fa1160d0a00bc011009a458a00ac037091a113c8f540138c4a18c413e4011805e004400988f68023157c375802f0022236c03880150416005c46f81ff24f62224a3640118076157c00b802f11be0e4c00882cb06ae0d2400988f72b724652009c55f0076005c01788df0726004401e803f25f2489431e865300260a5c01c403b802e00bc1e088de805f00ec00b8011005e259445f403b8022259401d855f002200f401f863d25f21ed201dc55f077e0e4c12380110e7a224c44f904910220db415f835706920fe2017c3cb005e0a742af839f002e004401d895521ae0d241ab82cb06a224c201dc243053a157c1cf864f00731cf40088893113e4124408836d07ee0afc1a48356805f00e41df802e807300f401f8011013e4be4329829d0abe0e7c327801712ae19ac42d965910e900be01e803f00224be4329829d0abe0e7c327802f0072556439c8941113e0b2c408938906ad00e6372855e805f00f401f8011013e17242f4829d0abe0e7c335885b26c621d435b9136802f2b0400840139ebe1ac44664011831601b4008803d00e200bc0e880c500760aec03185e9002624144ef898b12de172c01c82a5139a01bc4684013805e00ec0e8801311c225ac4af92ef0c82226c41b854a8027018c2f4802f0b9600e400988cd0bea2322009c0630bd2172c0178013120217d447b401380c617a42e581d1002619ac37694390fb6130c4c0401380c617a42e5806d00e200bc15d8011018a07440098015002e00f44d989cb1ebe01be0e980bf1acd018e0368071005e0aec01d81d1031601bc031896b007223347af807280c7018c0368071005e0aec0e8818b00de0a94039c36705d100e60368071005e0aec01c803d007e01cc33182790c72136c2534063805e07440c589051202238c32092ef113620dc8fd403b8076238c01789870cd6062c4c5864d03a24bbc152889b106e1314343403b850600bc480866903a2062c48286ed097e00eca1c88b4807700bc1418901097e19a40c589050c9a11cc0368073090a135c03181d1002a00f403886ef0ad200ec3e7889b105620dc25a8683085617a439b94db041a23f42e78f04807700fc0e8803d1e4200ec6e882e30d7a3e72377c02f0506240425f806d00e6121426b81d100de00ec01e803f00e21bbc7908dd105c60d9c7ce46ef8e46018c3778789005e0a0c48084bf0cd2062c482864d00da01cc24284d7002203140e88015007a01c43e7889b106e1a0c2f487372a4a35ac1058335035a38023e7c64d25d91cde01e803f0bd216ccaa74723805e0a0c48084bf03a201b4039848509ae01bc01d803d00e2375479282e306ce3e82377c02f0506240425f866911fa062c5d18904850712f4017818b0dde277c32681d10dda1c9433b806d00e6121426b806300220314037803b00e21c8c05f8d37181e0b8c8bd8d811136224caab8a7b05760d744ab8d7907c60a0c6c84723805e01b4039848509ae0044062803d0e451bbe0368073005e121426b8011018a00f425f86ef0e4702fc6b546ef805e1bbc036803b00e20aec1528dc48ddf0744017806d00e20b8c35e82bb054a3d5235ec06f00e20d9a245c639094d018e031802f13c2263c0e8818b13c61904376890909161cdc4b9448b80c60744484818b13c600bc4f092ef112641249f0895b113620dca0b85e90fb201bc036807100e6172c245914b234e234a2dacd7f050e3cd222dc1ab1bd10ba61a987791eb50746017892711ae0a9403680710576018c4968011018a074448a80bf1afa1d742bd8d7a83a3235c1e5801100da03140178927054a01c415d8d77017e2452017c9190316018c037806d00e201cc1b3802f1212278c1a9839d08b617a40e882e92295116e0c5806313c60e741a986ed08b6274459885b488b7062c03189e3073a0d4c48482e988b6465446988930cb2)) (q (ReplayFast.packedGroup 6 0x2f7a619cc331b75329e0118ca6997b196ca5a4cb9806600dc0188cee86670154971833286430c8486e86e0841f08bc190820e980330046d6813d1b69160e2618582992b326464a4cafa87a428c1f24cad804a544a64dc37d0dc131ae85d866f14652ff6002827517fa323c64d8b7718d50c4e28485e686230c447ca8e29062a3d12188c3131c2a0c44702431386260c5c79c4ca7804e05da639cc731ab924160848904994b06847244c91808a3242619cea31d7e39340de8e9092773ac46198ebe91ab235449d8d4b0356377218fc31f06bd328e05980809933089c10f8225042a3c5264ac2151929325ea26802c866716bc3704215842a0ccc6014c95844208a47884c9382da00b20e8c1d10f3e0302648c047008634fa645c0db1955258626284c312c1234e4698ee29913354c4238de6990f03540668da0990b00cc9d74c01828204ec6f54bf798022fda535ca6b1e6510de69684371b4117762ee80a5010a3662420cd651a2202144204c83819631dc025808096034fbc05b4a6b88ae2c021e8c3d114d532066409005089a3fba640c45708923fe263ec23304720c0a63bcc7d18ed152e2a58d5c98fb03540688ce898ef342c0668d5c98eb39546b2819f1bf931ce6fa81ad1de5152e2a58eda959f17d45674c719aaa37a40d68eb493e30aac15289f0908334446e188411bf931a615582a513d5317670c8e67033e361262dced518970fd4763460d8c1a2d9c0404c4788923fca620c25b015930de0278c36987f09645b14c3d81e204a261dc25b174530e612d8436986f24a401681c3061530d60a1813b1bed1a06024868098670fd47664c3181ca1372617c403005930b60a6853e984b13ec4dc4c2382ae501260ecc23184a30746724c258afa3392611c72f0e5a1dca60ec7310e5e121e2b8848684ff113c13f49a5889e10044d24c178eba1dca60ac6270c66129a608c335025d303e7618eb507ea3b42179c09f05e61b822e0c5c10851303613595029817011c0218d529807300c605822704323cf2605cc031e5a08747ac4c03843608a41128f30980308741148e9a97ef3a9c10d8ec497eb33f410d8d0083ef1eac141400f83ee003c580494b85a6252a5f9d2f30b39250e3898526927723540d281a11a7923ae4758943127523ae6a58ddd035a3942423c1ad1d492106b3080a4907705043c644af9afa397c0cf8e0e89572e3c25784ab1b351cae69d84ad1ba5000e22780028c1f183c68b88ea8aff15b4297883b0afd14061a885008e4b1cac123866b295e565233bc64f04861c9423b867717e6211c420889b21c21ad49044bf38d7e1acc84c470788c613721ccc70d10b10db61cc82450c9e1c1c1b6482582ca43dc824923720311a0e15589ec891f190c41b8825091e47143414bf1813e16ac38a933097db1bb485b4be98e52131423a868710ea434cb1d8360979b1dbc1d94bcb828605146da4bc98ace13c4a658197080e129a5d1c03327611e762df944727c510ee06d93d90875175e02884611495119e235879c84db070c2eb804f08ce16fc83c826d08fa4fa25cdd30926c91ffe1e0912702ca1ffa118d1bd04622732107c1cb041d2a16026804f0679199633586690cca2a125c9c4e1145d2e1e9b98a4f949e095c12e8d1c949f293c68a4b7784ba2d8e2d98a32966b13142618b34966709646914a71835e378a382c29314e10c663828318966315ec2bb8b9285f72f2c17d4575828205146eb42fb8aea0bea597c6150d6a1512596c2cf03d52c2e27385d496071b94b3e4afd96c64a9a560c3e327e92ab6161838f06d9223623f888c912b167c44a873c94ef05fc75b481b82ba29da2dbc6e71036208c2db871d14f7073c1a483048d13190c262868894ef191439482430cd60a7c343887521a658b41b04a119a223bac2468ef693c708dc11e830893c317f4afb49df849250ca4edc4070849275611c823504e9274632a867b0ede1a924e6c98f060a0b3c10549cb81e24f524e3c0cd278126ce01880d3211926ae06a940087bf0f2480a83de8ad70e5c2b549a5a806123453b49a182e225924ccc9870ade47fa3a8c56f130e1d3c3a888432541263e1658304931708cc18249878ade22ac94f436f8d860dba0fec1fd0f22566c2904973872625ca300c22b2a85023e04780b6840f081c30095c8930b11ac26e4981874a523c12582cd247a197c0f395008bb3176482a49738c821cf43f5c89f10221faa448c29f29c9162644890c5217d0f761ee858892df034c10c915f14211f269e482e50f921e9c4604011802240e2435c01110d52236008888c92d700447954965802252da089c0110225257e00895a892b70044b0b4959802253b24abc0112645255600890d892a30044afa494b802255c24a0c0112a2924e600895ac926b0044a6c4931802243420bac01102e924be008913a925b004493f4929802251220b5c01102d521f6008887c924f004498c49218022433a48ec01124e1246600890ea922b00448d9491380224332488c0112369243600891b6813b004404e49098022432a438c01110e111f6008847c920b004486049018022403a47ec01120d523de0089062805b0044016408180220202478c0110cb24c622c4c1fb0b1123ae69382591e39238e33d83ec8137026c24145d58e5e57a22c4c5d5218a1622470c6db0da61b64366960a91bf) (q (ReplayFast.packedGroup 6 0x287a5f1ce01047654925efcbdf17c537ce15286431be50a5612383bf052913d61de84f491931b9438d47ef82964c2a149c3cd052513d637284f48c470f4c58f44f5858e13d431144f99f763ee427c8e1c8c271bac5a444f58c2649ec27a87ef119140be204809a9123550442988908c070d2c301502da9ae0d1a80cd1950e72193c51950158162083484d82cb068d3fa624a8f069f570eb451141d1808607426eecfab1dbd06be7f48e4b035e3772807cc351b793fe60199227117d03360668d649f4b07143fa483b844a033c41d4c15813e344cb054b2d800a104460a4a5f87960f041e38a5e83e32cb49f681f085e733441798274970714bc5c14fa1846a07a27bec6dd17ce0c2a755c52f16d139fe03e807509b539ee2978b44981331140d28c089bef14bc5704d939c9e3b740d08df69a9f216c6568ce89a8b353c6a28e2b033e364a6a2c1a1034a3512739c9d504ea375617c83669a573fe477e42979eee39ec7df8d2b1baa0a5c7d04dd79bae3a026cac08d1b291ede0798087117e1e843d387b70f32059c1c893c09bc307145ad4ddb9d56355a1bdcedd1c9e06946af4109a60a0dec1288109005934ce6998e829a5f34bc73f4d4f9a9e39cc0d58de09a6734cc7c24dd79f023f147d38d31052e3762699cd331bb63f2414b8fa89a5f3df46978dd71f863e9414bc8bf25520a5a73ac6290c5e1aa2716c0e920ad36566ca8e75033e38b260ecfd51c76068473f498585960c1a023c047008635ba24dcc1d09351a8607586a11309400e31586310d513a3e7218e8f01ea37927fccf010b323bda7f4c1a3035237ba606cc0d04d6008ca304f619caa35940d28ee29d57391c0d28eba86630404198813687e73aac76483f31d71023e071826f011d3c664988306966703e401647058e0a3c645998f609f5739440d08df89a1f33f47d58d0e9e1b01e4b254d1b889a3fa2689c09f26611c163828d1b04ba3c32382c25b04ae344a1e8c3d10e093eae2e78d089f3b14bc5464ba788c6117420743dd97162a5c5d38b1f07ba2efa0e4c22f03913e563729288910f1be4443871c9ecb1b9c38e4f5f84b23a2a7acc3f51d653d1651c8391169d3cf63b98c749e73023476f4f3589a2133c040405f80fa017a792c68f1e493cc61f58c949e5709240164eab9e560fc41f78eaa9e573aec1fa8eae9e4b1a5c790c0e5011d1abe86a86ae9e2f445c6dd4f078d1e3c1a78ac6290c5e1aaa1efc35107bd3c461e690152ba93c3e171825913f920163168627100a1a92031c3c100c5108e169842306813c260ac9110884705641af929b274223f42114f078d2e18ea64bcca7195a03fc64b446988da11a43544f0588da11a43564cd3800a114c2238cd29d8b0f042b5880b0c911af61ea86bc9d7b0d441a98ab69d471ba45754e9ba26250d274ac2b105660202748c57b1d13193425e88949cfb0f3c2be859d0f024a4a597c73d165e1cea738c3ab1461394e24a86aa9c9b0ec45184e49877e2202445d0d50e76224c87b9013111538de8488c748127024c33f923925ea1502718c4e72bb138160d38d5a9bc716842b34093832a024a145d1a1050a0a2c6b84d519c0a35440d081a51a9135466a881ab1bc538166cb8e2f033e39da049c18901263814a09814d18ea4fac0634e29a0f20ec48434e059c0a024c0ca8d0a812719fc049495182de254270fc5710af62e1270ac9570681381633f903e80e70f3c039400381aa000a6e4d11d1b91380611682ba966315f459848918c8a22423a9c3cd0ea50bfe1d382fe987b04ec61e49c38e22270a3cec2370f3937d623c934891bf0524885486b905221aa115c22b11bd2e062e68b809be719ac92c4941874e2502489c37d1225377e0f394ac89731c4c25c495f806659522d3c3c50b4d256e389895e92731c4c4ad492f8cc624e2243c639125d116e757845b1aa9088e2be8486811b0f2c0464215842a088a3c5c0d50f15374e7208e83033e36a20dece511d8636fc74a81bd1d4937469ba83ec93df0a9415589ee99f7095c12d8cfa9b9346f410982cf06091a1e85c8686965b2cb40f84cf999f233d40d18d0c973339546fe81a31e012e3e5a0838f15bd12ae2558b99171d37161fa8faa9b7737f478081ad1ac9364606980d51ef5354e6a98f4897470b845d14d818cfe0aea6b5c9290615359e3b08c9a9aa70c547194d4d88f616426a1c6cb0dba1b6c4864bef97de302269fc66304f534f6331824904f134deb2291bd04f134b6135953a9a2b34546ef8d4d035639c268acd2d1a2a350a696c1a5033e38a2691cda11cfa067c71c4d1f9c3e361c0cf8e6898b7316c75b4d1d8ec2345e72a8dfd03423b8a14ac2a5052934560d08d909a17418475b4d019d5e0684722448b8c56122a677c5530acd072e2f39475039641721f9c3f31d592cb61838b2d0605241636e86db120933a6494830699cb37ec77f81a31ca504ce07b813299bf0e4c562446588ca537a64cc049008a37ca64ad2d911a9237e0e188de8447325464c8f0704463d6266dc6270c6a09f266cd087068509be132826f0c753346313863504f5333694d882b29dd332e31492448c4b1894afc4b798bea17bc5bc4cc9812e0322663d3f127de05da4e1c3e31385331615582a513cd09ce1399420998718a4aa84afb854a29ca57cc67f15f617d457c4cc1ab2e1a1a5efc5ef0bea) (ReplayFast.packedGroup 6 0x24122d0c6270dba0c2c31a8bfe851f036400085a90b5611b417e8bea81b3000406c828f01b200042d08807033606245104807800218b431381590ef211a42a045a1833641ec147d24b1291036660280018c6a1b742d486270b5e00042d0801101b2064c13d828f06420c1c0f78c1b0f0e2ff461f83f50f8f00142d48ca927ae31b23c3c5a90b5650945d0860a86431b74190842b21660c2a147c6350c4e09ec36e85a90b5e0a3c18381ef219616bc31a862704f616a436e830703de042c613428f8c5a189c3bc8c211c5a1aa206cc00117d60a3c000832101b21f1c18690b3000a10442d485ab0b5e535c5da40d980020a3c18685a106421594313862d0d5242cc6469391030e03643c34321861a3082147c00117d6201c00086350c4e0a3c0c3827b21663122147c807000216840ce86d10c5a1b6c36b86270d96305c3b987790d521284072856726ba135496c807f20160c84630828f1f39201e2d080010022042c60b8b79030e4b643c3cc0918ad16863168627177a189c31685a90b561814355903d00ee01ec0dc8c66800342042d08c8f0f8e333c0cd8195217a1e6c0c48745000a00dc2d48cb30ace12146358a211c52300c05580610f0e201c3ca8c6100022fe266ec0c7181132ce2b08c6b14423c6c4a44a218c6a1b743138279144131ae31a8005082216a431390bf04f231aa647c7450c5a189c35487788b4342043a2810b2116066c0ca85a094430c24337c6350dba305c86d45a1a126042c00284110c66189c2d0838d0ad218b460b877326ba18d4313827918c219bc5104bbd8d4e2ef208cd3a702a208e48888cdb013b04645be809c991b189c31a827b18df001420885a918d52ef65de960496f318d4313827b0dba16a42d78b79060e07bc613c83317c12de631a862704f618b461086a92166425c5bc4c218dba16a42d7877b183f0c2c9ce4c0784721b4436d86dd0dae1b2c93b8b7d12192fbe3528bee977b16a42d58bbc96f742cc1834805a9fa0adc03c880496f32cb400284110b5216ac658892319662de45bd4003800a33746038c8d00052ffe13b90cc97c31b741839381165a00142088c8f184231bc5ff8cb11e1e328256ecb2d0acd248e0028c6f0b6632ca487cc1f00a2013c02686dd0b5216ac50e83091836243c491892515ba2f846548cb31396309a86aca1d0dba0c2431a801110ba4342628cc5718a20fbc62950d19066314a867c1871209339e0088832996b336c63cc0050b5232d46738c0716ee31e2866c8331969432e5fe8833187d2fee12b825b17f5431e2d785ad0ace05ac0ce4949800a104436886db0dae16a42d786cb12920cca83dc6350c4e09e400284110b5241ea862d1430155430611c86a32999312666d80050b52312285fc00508221b4436d86d70b521b2c11a82f5066530fe00285a917fe31bc61f8cb2976b42ec9288bb4a17b31340698bf8a17333bc0c38b2ca117001420886330c4e422a85bd0f90acd42ce00284110c4e16bc11a926ca14f013402d4ccf999e0012646cc79042e323284bc6dd061618d43138277106720cc7a25089a1123182849c5a90b5e4e3c1d8877aa1171d146f14c499892314c5fc8b7718c942260a28c509857318409f8c2aa0ff09ac9a6507d8caa4d3a44bd07f131e0cf438a8896a0f7461c64e8a32985b18b43138c2ca0d718b4313906b0d4d1d3603580690e9941ae82686aaa0c72e0c25e8eaaa0c319ec7f24a218a5e28845208e8914510ba623d82e88f5751ec3d592a4a06b12b481a505b8cf6195c9098cc8a0b31cbc33d8e538cae394c31d46238c462d3a616c50d18594156511875d2459332e3128275199642ac0f64cc9999218ea680cd011bd130b62348c2ca083391c6ab819f1bd540b681683408d331cccb1186990c7532967648ca51bd9403e250937c9fcb1ab497e86aa999f111c2288cce9fc34ca476b4c4788ae11546234fdf8b22510c2ca4fb58cf6165277dc71706852e7613a961904f51c7e37c8b9d0e3d370677d81431b813ece825803a9c2b1c5c70a4befac0a30a404540cd819a3442147cbef18990a2e1458f6d1e660a3c6be4f1b80fe01dc26a4ef1a7d634aa109c21304153b9e315918085d33c54b04962884270ba41094ee58bb644d224cc499080934f62928d3d0dbe24725c3c6df0a4d2d8e7e38f1b1f662e1c5b14dbd8e2e02c26d6c45908a23ed2662cecf198a3b42139d38f04e524662918051123134f636386cd0a49143e1a990408a0b143c2824cc38b323aca5e5cc35201e04fc6d6445397963f847fe84531fbd30be6178ef108a23b92617c455089e3b9a5e5c4551fc9129e5e58dbc807b330c331803d1a7a30bc2534dbd9d8205046de4fe5889e115c7f24fe188a211647f05051883a1292505ca0b0ade28127afcd031ebe3ab281fc30d207d0a4e1e18292a0871f1c5964ecd84922452553c5ef0bea2a9a662c5991d99281e6628a06a0830d4455c503f849619843128ccb0c7540e67e184fb1c453e361a88aba8e973e447c68f8e89271be41a982c307861d2c2494e9b80d2019c1b38a8499831314660859e9103130c2bf43d787ae3a6c4404b298df21b9459450358892453a710c4f709fe38827ddc34706824e8447e4a3f853a28fa448c5ef112138761a88e1c9f730f34ae5909322e116de2db8898887f00ac21f4e1d878a0fda700c86d203a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe000806700d6150400280110152000400680110b42000a008c00105121d34028804f009a16ac6708c432432309466b400d8002062402590a6800b0004002818518ce000c0328c1710090016313862d00021d3402d86a900220134615800300a2334c0068067009e010400280370dba16a42d790b9033a109c5bf908d06161e9c888890e80b71de463340118002319c001874d00ce1b4436e8c8f182e0c248cc94e880071d34028804f009a1b4436d85ab13ea2d842169251137100062d486270b561b2c0018001032e06640c78011061a1d1c5f393c718910046001818f00020364001819701150006001818f000600040cb80aa8003004400180010c4e1b2c48681990e8e042c9d240118006063c008800300b602ae0cc8b788023016c045810b0021022e36e86cb0db600043688003030a221456e401180b618d43138003033209ec2d785a90ef616ac30280110dba41ac510405b832e000e02d8003011606541868be72592306c31386cb0e8e16ac2d493c71efa442c0a487c72146143a045c00300b602ac045819500224b2450e819b01520852045c0ab0006016c00086d10db61b7436587c5165a05fc44285668007016c36e85a90116000c1868193023224145fe830b187e2fec0f78c1b140107be186832082331e1c02d4003811618d436e85a90c4e02ac13d8003120a2ff41858ce7187d000e04586350c4e02ac13d805b0dba16a42d7877b0616000c085931519ce2f82001c08b0dba18d431380ab04f616bc2d4877b061616ac302805b00021b4436d86cb20d605fc44280028157064c02d408b832a016e000805b011602ac08c81ef061a2f9c6244215965a0a3a0f7c05b0116046463380a9165a431a0cdca1d1969046631980010db6576402d8c670b5a422a045c05b0b5216bc5bf819b0232306c000818703de022c36e86cb0db61b44442801101560c2c0028411042a304c6318c532176282c1c88ac8842b000402d819b030e046436e86cb0db61b4444290d50acd046636e86cb0db600043688187110a066c02d8215094204642b342158002016c0cd85a90b5e2dfc36e830b222205649d2408b8b5216bc5bf80ab0dba0c2c10a8c1b0116319210ac5a90b5e2dfc36e830b222507be36e86cb0db600043688187110a016c2d485af16fe066c31a830d10ba159a055d14d0f8a4e9202dc6350c4e19bc055805b04f62414624405b81562fac055866f00021b4436d86350dba1b2c0c3888500b62b4c482405b8c4e02ac316866f00b61aa436e830b2742403a02dcc6701561b74185818700021b44316877706be1db419392d900b502ae13c85af042a16a40f782dd0cde38a463d8949033642f40c4863300021b6caec8c670e8a159c925904319a602ac6228c1912be318213cc215033619bc63742158f36066c31980010db65764313866f18ce1d1400284110da218d436b85a90d9609541d882790666421c10a90bd0ace492c24290892086334c055903b17f11e6e337819b18d519be33789230b5e16a431a862704f61dec3cd49238cde000436886db0c6a1b742d485af0d96061c44289230ef62b4e18690b6924719bc3cdcbeb0dba307a337cc670216000431986db2bb2422a001c6350c4e09e431686d10eca338c6148c9d1415000600080030cde063c0ca81930b5a4b2450e8cdb0f8a31e2337c0010006319c2d6c6a301520c342b291248233189c3658b7a81b302a46334003800606540c9818f000205fc9648a1d19b61b4436b88df284a036204ec5630b29000e08c8003013a189c36587470ac61444628409d82320c3400082390b5a065c0c28151013a44422d6c0030c4e1b2c08c874700020c342b18f7d22261dbc2ca41198232000c6338c1718a10a3e00284110dba16a41828cdb1066248c6588ad3194104660008003051e065c0c28118851f16a42d7828f16fe42e40ce428f98ce305c11c86d10dba1b2c95a830b2ada450c1a34003851e0004001830983322f940c485ad0dba0c243cd866f0ef2305c1598189100b337462b479b8dba0c24316862717dd16b62d485ab278e319a001c189033600045f281990da21b7411c914317420ec4603800322fa20143b985ad281e50541a345ad800a104431986270312066c0cc80370b5616b43cd8de30b1e110c5fc90c5188a09fc62f4003a2862f942d485ab229a4f1c3cd80029743450c11c86d10c5a1b7436b8627273a0d7cab68d43068e305c35293aa96f70c34860874681b32df46a140018002065c0cc818f01b22de65bc8bea81b300040cc80d90d96158c2d485ab0c0a41f42ca40d98002063c06c490d88da4ef206cc0d917d6000406c8197002224345bcd3a71891243631a8627032e09ec36e85a90b5e1dec486904d14430c14868490d8c4e16a42d586050c5a1aac2d0cc1718ae31341f88c5281b30664000c0012476036418680010dba16a42d785a1249607ac185957f17d5168606c828f8e8a319a06cc0010da21b6c36e86d70d960a3c06c801102fe064c2d08c2d27fe2432403c1411ff1168631a8627032609ec36e85a90b561814482830b21950a3e00080d9051e16846168807120a334405790ce920b1b742d485af16f607ba403c0010b42189c316828f0d5211a406c80110c6a1b742d4830b04ee403c86545a18ef203645f5828f01b2004400085a1216633440578187282a) (ReplayFast.packedGroup 6 0x31dc24b8c91090a0954038813924720454288869f29e23ba46244115875643ec24393050cc6008c88b84a5016a092c47186d1187e12540bf8c7704aa2102038c3ab0ac2121c015824b10ba077c0e182d9260a198c01190fb222e129447186d1187e125405a817f18ee125c2b28233090a09540e38e950a163004038851129e253cca7b8d35015a0b843cb87a5022901c66008c7700e232442428dbb0b2a35343b084f300c218241898c2f0fce02b481d87970f4a2fd49728db5043636c25facdeb0436379a3f3cced19ea2fd4476406197ee3ba4a928061207610f43f38d071a1e10cc684450b8756121c16c90fb0ac2474c1f185950eea31120e3c3ab0ac2121c125885d03be070c16c93050cc6008c87d9117094a238c3688c3f092a02d40bf8c771922071c2428255088a142c8e983e30b2a4bd4a788c451a6a1a7c7848c351893358c81d821d1911142e22280b5075643ec0bf8c770aca324424282551802142c28894f120764bd434f8bf68a1730042228c771922121412a87330dee3124a09853717ee142c81d94f098931ccc6958ec70b2a3534ad086db23de3af2622d0fb090e008c78b4c3f875606149824c37990e40ea252c3ab090e4c1487d824b10ba077c01582330ac202d461b84a502fe4f74a738c3f188719ec15d4c3f8b2a0aec3488d2a986f43ec1d5824b10ba08cc07586930575121e24388e385b605a48ec4487816a0eac12592cf090e42ac42e90fb0466198c61f902323b20b4c4718c36987f02d41d5824b259e121c855885d21f608cc331816902da30dc016869320a130de2439239057604740739371033a10746494c2dab3a41f2615c65518531dbcaff4c2783f60a7412194a88d1b0f045ab426f8d1a09ba071c0e320fd30961e5954c89ff13fc27b8e3c984335c418a8d4897d339fc09a4313a41619f418947eb845a2fa22e2c3930fd61fea1d0c0fb25fe1712164c3a10591307e02691a498371d3409b4c198cf64db21bec733049618ec1be9017237a40bc2f34825875a1984125809f059a43f4a4783b30dba077480b4813a922070c4098c368a07140c29b436fa09205941e0836f104922065b4856316d622045af4c15875e304e3bb904a981337441c34c078ac6164a5ffc70317fd301680d8ad097ff14bcb394bfd943e2fee3bb83b2872f15f41ec8397163615ac44988a520652fe62be920511561e04755859c97df0e44a8e4a7b878215ac405902a86e31be41b84a218726091c8509131113e2c0a3ebc7d710151f669098a2084bf227c408889b0fb2097c53d83f697d719e42fe90ac90d316942fa8868886b0b2c8e54293886a0a4a5f4d1bd13992f9e348863a955f3a5432c824b0756522c13d823719452aa6a778c0e8e3f0d4c38f4aa7873e482415590ee87a30f442f685f5155d0f465538aa885270a4c1e84be5849a3caa5f1d1c129ed2b7656e8b988dd71bac5db433f8d9e0cfa5f0c1872be12f661ce8cde9793027ca494bbd932a4d641834bb58cb21b5a5add50516b653a41824a05873a0e7c5024ba18c161a921e4c3c9079a29922d3ca9916422f042d38a3a973706148ea4b7f89be551a5bdc2f103392de6a608189251d2a861d3885a85af42645af40f7805a246407b82d693e327c45504b2d966e44bc5864683854a1a0a585c6f10e2a1ac227cc4f91c4240e2580caa3054a2f6256ed1c11b752b4eb11869a800300047294ac980024162542c0011fc128ae000905a944300046644a1d8002561a505c0011fd11a6600086988a0b000428247ef80021fba047c001011d126e000849a83e300040f8496f80024fea4b5c001182909be000826e92bf0004790495180023c1a4a4c0011a25251e0008f249283000464b492380024ff2489c0011999243e0008b9a921b0004585426d800209b21abc00106ad241600092dc8bab00042ea449f8002127a426c00112d516e600085b890570004ad2451f8002147a402c0012c011f1e00095dc8f8b0004a26479b800241a23c3c0011099041600081048ef700049fb42f180020bc234dc0010d35145e00085168e9b0004984474580023b5a391c00125151c66000882a8dc3000451546dd8002244a061c001018503ee00080fa8db70004832450b8002142a36bc00120dd1b4600090728c77000431d46cb80021b82342c37b10ce364a219c401086519be00093608c6b194c96546338c5618c4352462d826e04d401080750189189e000872f0eae326a2f9c6430d090096012802b08fe24022d9c0010e5e359a2d7c6fb06aa17cc38e45ad9df21c6477f45ab82a20be488845a9a016475a2d0c2a507f9128618781270a7637e224cc6672a32251a249c3c7206d10b6a798d630e32109ea7c8ef887af0d4450641af835e37720d8c3d7082206a40d88d4a88230f5c72881a51ac10f5e76f8e051c950cce230914086630d4c7c64213a10a084a190ca851c290c361c78492861301dc5f1428f8cea0f5a144c6751f7109fe1e2925e84f31b7c4a8421586621c8a0f7c3ad20a90246048849883371b94751411984c63782085d169195d036604f894081571c44980408b8c862fa202dc0fd179100de018896e802300cc13f400d82924c7a002c5b31391000e07b942a8003000c25a800080070004033806b0a8200043a680690b5e16a4001830d03d6019c032806b00221d142b28b011891)) (q (ReplayFast.packedGroup 6 0x4943b7809c83f3014402686d5170d049603885650eee269c3ae8961024907d60ae8998824b019c032804b009a06e42a540bd8dca26ba038c07116ce012c027804d0966260c25a88eb017a25340b8897f0ae22de449988e703f635bc4238e06817b013402588eb003600641b48177105225f42bb804b00a22d9c4c188b1009e01344738ef31bf23a947768d6103f207d4224842f01a202f409244b38af6014402584b30f523fc2259c4b300a201342968523132512ce028804b0f5214bc7f84071896625ec038853909fe1abc4da44ff80ce01ac40c84ff137d14e64bd881713c901c6033806b09fe25ec03380510096013403589b5132e264c29c85790ac23fc4038896909f646ba27fc541183d12ce025804f103212cc3b789910af613fc34f879d0c1a3d2c6ce8287121513fe02889910af6013c2f189dd09fe15cc7f5860d897a15944ba4573809e012c2e78d6f095a3d2a27fc05100963fd46d384ad200112ce028806700ca0134034806b096626444c48b670c1a260c2f785730f52148c4be852f09fe3fca2b9c05113122d9c4c1806900d6013c5c0856512c112ce3bb857316ce01a403584b300a2013c4eb8b81097a15944b64573896601a40358b6700a2013c2618b81134512ce033806500d201ac30685730ada207425989bb10522712259c4c30bde12ca40ecb67137220a44e044b380a2012c7f684b31b3d20664bd881780a20134033806b0a82148c02585791fe214bc4c9479d80a2012c3ce8f728fcf014402786790c411f26025804d11aa31d460b88ea886f19fc0328069054a10da3d8c6692c711eae2b690e08f3b35ec2568f768e6f0adc55980f48e4317f4a9241cb8e1a072a368ca3f15391a0607280b68c1f3de47bf85991f0517962f2863f0c862c3a2f2cb1714ca2c1c5868b190b4a1792304d521244917ee3f0829086130c2415d45eb813e24a436545e5898a11d439245dd8cc618ec1268ecc8b8317ac42987368887014401284428a132f645c78509071e158456b84af14b5142e2be8ab08a132f645a744afac7e411224bd17b113a1e04914439592ba0e52243c95d16091136321866b054a3302223c1650ae2414c82788432cfd10ee76e913d1fa110ce73081a31c21105e523806316ad0f7e2be83de88032af41af8ec6843b08747614345859a0ea4a6e42818e2e0a04426406d8fee01b218fc6e90736486a177cedb0eba3bda039c4c500e5038607081b885bf0e6cb3442bd9cc6384c0cf8d7e84e348ac896870f0e9908761af831f064606ba0fbc0ff2455071e16883068307071c0c18d8f009a062463a41c7830606546c7418d949a03d20c1cd65032635940c78ceb071a060c6c280511b36013c6b8804d1a92019c00e8d3b03ee35b40c681c7233a205c8258dab0b9e40a42f28925073a27620e3c01f00d6109469d804d1a920b7446087a7106a013c6b881f71ada060c6c282ef027635941c680511b3601a402985b1247a16fc6d5821d0b9e11344d985fb01ea19fcb31418d809a35240278d7119d607dc6b68d6500a2366c032801d00d236642238401031a0b7404f88c1038e1e9c12a825b103207ac07a85b1082e0af424689e12bee512c6d0418d809a35240278d7103ee35b40c6919c838f01446cd8d99088e01346a48ceb030623043d087a7103a1e6440c81c704e2369427d87ab08661c84141427180a2366c0268d49027603c49818485221907de12e87c8831b36640268d49027603c40288d9b0b6207dc0874183809e01346a48c210876060c0c683451a7506366b28067031a363c1fa910b01e9060e00e806905ba060c6b681e905be09c41358d8f05c70fd407a42df80d20b7400e81831ada07a421d804f009a30846b8821b1a9204f40288d9b00a633ac01882df1a7630f417087b11b1e09a407a80d313661a042238dab102e366216fc2dd2c29060e02682e305be34ec6c7818d030631d221dc04d1a9201446cd84fb1b4a13cc5b04437857603d21a2c8551879053e20c819c81eb29dc75b80f5090e12bc06d814f037103d675b848714ee12bc24b8eb7032a371c75b848714ee12bc70790711eb63d9c4e587a10f4e1eb41a28c3d09e63adc2438e0f14ee397c25780db27fe06e47c0807d01ea10ec7ba43459d6e121c53b84af1c1e397c8388f5b03463e1418783151e66459c8de8f7b1b223c4c21b8344894b03844f9443f88c23b942ed843e890f121c0bf8e5e890f052464584a5195601e498f8f7b031e371c64f942524ee3d6c0a08d7d01c2348404280cb006603cc0d38f8527b6121c3cb89ab2806271c2428f7104aa06547b3860f27aa1e742e087a31f0e2a145354487831e371c252942524ee3d6c0a087a5090e06547b344bfa856146ca1344a5991635f47b6817f034a397a24bd2d91a41121ea9b88bf05ca3d6c9dd8f12886f1154224844f1f023dd47b8850923f90c4e11e88f6838f321c21b8c870bb90456170821b190901c625f8d4680c3121c011824b07564c144718663094a1b4461f82d921f601c424b8495222e21740e1802b21f6237c05a83ab0aca238ca14848504aa045446f8c0b197231dc3b9942904aa5684097853b00fa04e491c84f30d3e018208acc0b1b8634447758ea91dee3b1c227821b028230da038c3ab0ac2121c125885d03860b649828663004643ec88b84a511c61b4424a80b502fe) (ReplayFast.packedGroup 6 0x1ac3e48cc7003b158426a401b80320014033801d00d2006c01c82cd074e010434b86a30d3a0d945e48aa1003e49b4125948f030257c200fc005003e41d201cc01b16ce00140338051009e012c026806900821a8c3b7835d007227644a2892b00e2241ca5d82c11e5a380c79b83c50dd231fc43f85b509be13f43ae875713ea26f201cc041000a1a8c032806b007243ec26a40398082001434e801b00ce019401c85690f5206e40684039800a010400d806900ce0d743b786a3097604f40788039073a049445e413d80ce01940b881b90f9100e6027804b01e20e7409288b706a212d401c41258c9e2252078c91f122e236433b88ba81a301a4033836500960134216401980320194002806b09aa136c2b084bb01a2265c4c9857f12f50346033806b0a82012c0c18051009a1c3c99f85270ad2137c0ec897b0f0a4382020c00500ca01ac26d401985062642002c019000a034421b88e700320102068c9890096060c05f890280e3241c4ec81fb1289010625a820080371c441f18070800b0064002831500360104068917728861c44078897d126613d44a640f1a2ee1b540348b6700d619ec7f2929703f103464c883cd11cd010600c8005062a0104a21806700d625f429f852f1fad010618a8991062a001433f801900a2007c025804d00d6060c7178fd31f9e11240208dcf024a121407884211f99010602082dd000a00647e980511f9e1124025818301a20134717801b062a19fc0d688c10f4e207c26680bd8c9a3e52020c00500323f4c0288fcf0892012c0c180d1009e3d1c0268e2f00360c5433f8041003a01a405e93412c2a373c019813b027a133481a88310432085c3ca80f51e3e508c0f4826b1a5104f60268e2f0096060c0d68fd9033e39dc466855313822fb448f412581a213344188795033e508c73b81811a5102f68ce8f1f009e3d1c10b80511f9e012c0c1804d1c5e02f4b0a8dce81e312340cb8d28817b112406888ec80370c54002801900ce014402780410036012c0268183131a1954aff813d023a467405e8e2f1fa63d1c7e78dcf1e3e034422480f10276049205ec98d017a0f3c1e5890a862b001400c8051009601340c1828d0356597c719428d9fa612b47e741f980ca01a415a40bd8caa04f4034806b16ce182c4e8400580320014028804b0ad212ac4bd4005803201a403580bd03f20a345b38005131a19544e8813d0c1500160fc80190096060c00280bf120d0a364f28005132107e605e81f913220064141c04b030602fc48541f980d200640358b6703f24182100c04b00a247ba0fcc067221600640258183009a38dc77b8187030a06240688ed5073e21020ecc97f017e23ca05ec0bd12f6001600c86552bfe04f48ce806b003e109400d8067023a012c0c18051009e0104026800501a212b43958e331e923f74791813b01e2113c092c2170f1900160928004827b57fc00e801f20961bc41db856529c1001600f806b084a46747f180051e510496025818300ce0144034806b0fce19e42af83630a7a0de41468ffe800b01447f7804b0306013c034806b0c1640140fc8004817b006402581830776013c026806900d625ec87988a9114e22944308823017a049409e89cf040212b471c8f4f062a25143f3860b03b22762100c051009e01346a985d1128a1f9c4ec413d8df245ac33987270032012c0c18051009e0134034806b050608042f4860b11921f9c33c855f051a12b422a8cd51e92354c10d893d115e191c09e428d80a2013c0268fef1c723d3c27d8488840319cc393804b030601440278c810bc6267c4e485a50c8e26a409e8fef1e9e12c41b0828d11fd04f6025818300a2013c020804d01a212b42548e331e92354c1b0813d051a0802141c8610032012c0c1806900d6173430581d90032012c0c180bf11f507e625685cf1e9d07662f685d1095a4012092c3bb21e622b440888a7104619cc1dd86f9024a1b9444385e90d5a0a6c1fe412580a2013c4e78f6523b617a42f189d8817b0eec87988a910c2006409281f9017a07620fcc01926822764027804d06920d441a9894512560b2cab08efb03f223a44de412580324d041dd90f3114a43fc09286e503b20d241a8886d06a624fc465957712490766339804b0306019c0328051110e0de42f486ad222222cca7e4125877643cc45388231152218400c804b0306019403486e5024a0a0c0ec81f9056a17a407a828711050a0e33988870bd207e20ecc019238e0eec38093410b62012c0c1804d03f217a42c490e51192220c25681451c72597418a81d91e5250447f18129102a0a0a094c7ad0f1e42a409441d983b21a2c45c41f980ca01a415a86ac824b0eec87988a710460064025818300ce014403481f90bd222cc1b38379024a0d4c46c43799f4612b47cf41f980321b94380804b0306013438e858921ca23244418349095a14b471c831506f2013c02688ef03f23bec46e43798032049602580bf03050066092873500321dca038c2d323310066038801900ce01940dc804b0eba01342a988d4803301c43ae87550b22019c03281b9009e006c00c804b009a01a446a81770706588c1bc8381068e0d941f943838032006c03380650372012c02688d502ee43f474d805100d606241c186df12f1049603881250ee6019c032875d03720144025898d23360f2c483412580e2))) (q (q (ReplayFast.packedGroup 6 0xf2c1808e70851f10bc1478bb2885f1b94217844f086e2b8c23e8b4705a60f8c80d8889252e119a23ec3c10ad6222480d444f89e610bc23e949d0a6e113c2bb8b47072612247e1444f8a6e52741f1844f2b42281454783cb1f591226279842f0a6e52741c984890eba3f1221bc4f306da2ecc21b844f168e2a3c1e086e506023932244c43709e60db45d9867b0b224032227c735009a159a217c47d0cf613cc3728b1706a213d41e38127168e2a3c18d8a31085e2ed45b5844f09122b8c04f82cd291e0e945de849b0c4e041ca65449b874a523c166809f0cf62ed470c938729de48c495a8add03ba01c42d94489873a2e548c8901c889f113c9088936889f2c5c09384f30e5e527429b844f0aee3f547cb8e2b013e1d543f7447d975e11f421bc4f3086e0db45d94437951e1b945d785c5168e2a3c1e583e3175e0a945c280bf086e092c90982b71aed10de1e582d307c61c44152843707161fec808889b03e617ea23ec6e50dfa2c5c1a883c7265e28c454783510c821b9433582a5293e180c9a38bab2a4e2b8a23cc39d2c9a406a233d0ff241228c2227d49d06be3e5a224c44914621b1454744498df20b745478f1115c60e3c5a3831d80c22dac37c95d5063a22a21cbc6f92baa22ac3c083970aca2dac9148b84872f2ec41cb864f0c9a191c5188b6b02be2eaa1cbcbb10dca1be45478bb10cea0f3413095c5168e0e5c51844418af6225221bc38d072651bc5a3442f962e10bc0308981009a2eac5d78a8f0b822eb433e8182885f2ecc2b2839700c10db65cf828fa202229487f873506da2d1c1478ae3072e28c43a98a8e851f1cd4376839d0e722ec4327828f14610e5e5d88981175626741cb428f851e224c80983978afa4a04547428f97620e5c8ca8bab02be2b8c0308b4705862e142bc828f151d0e5e2208bb086db2ec41ec83970afa2b8c21b8b1b085e224c5d59033114a1fdc1b68a3102be110680e8b6a886f0e4c5d8442f96361cfa216c2b701e9109e22a84591fd91096318862b01bf037c0614231829a08c220fc2a501e9107626f90e0800b00142f54383800a17721c0c00510490186002806086f300145f240f7800a03da1b8c005155d0096002802486c7001478c4361800a34f201ec00500790d760028d4e862b001479a4313800a250217fc0051d2909e6002827885eb00146744299800a35aa141c005134105ce00281728463001446b4217800a23c2003c005000d08560028a4a842700144464205800a2592089c00502250806002895883f300144ab41e1800a25520ecc0051295070600287b481b3001406c4183800a24ba0bac005038105ae002893082bf0014496413d800a05aa09cc00510f9049600289268213001449040f9800a2472078c0051229034600286dc810300144884071800a2422035c00510e101a6002847c80cf0014480402d800a00b2027c00501010136026804f0eba1d543c3854f00cb1644028c005074e057a027c005059a027c33d8c19009e0144032900b00ce24448c295c1093600140268c1900ca402c027878700ce13a4166872f013e0a6421284eb0cf6195c488863b08fa53bc061905700a20b7403485e72a16073428283130bae119c34f82f502723314638842718ee3244a788c731a6a30bc2cc8c3b04323a92034c2cd013e46f4102806880cf19ec027876d0e5e3064032805100cd01a61d392b480cf195ca779057018601a43c3809f00ce04148ea406986fe23aa032c051009e19ec3b6872f00ca1e1c04f86570fb22a8407d806706fe063c47540678cae1e6ca65863a80cb013c00282cd013e24445cd8aa080a3013c33d876d0f0e30644ca810328522a82027c04d0eae43f4026804f0eae00141278251242256f485a83a7030a05a46a78187107200b42458235083a07aa027c04d0eae4844386870f0da61cbc2678441000a1a7404f849d092a282c20795f704a2093c17f802c809b0e9c00282cd00a20134a21867b0e1e027c48e872f125e541499f86db2522013ca7485e70462536a028c005059a027c028870f12222b22028c0050cf6195c35386ab08d601443b5917722724ab444786d32012019417e8df502e63f7a028c0050cf6195c35386ab08d613441669291013e0854028905d2012019452582fd1bea2b241bf810880cb00141668307060a08dc08d8f3480a31b4c883854f0b21013600282cd0cf64a4432b804d260a523c1c482132a0a2d6c31c94e90e420c1411982b51e6a4dc4a0886a4809b001402682cd013e195c33d872f06fe05d431d8479009e1c3482e810509e1013e002872f0cf6195c1bf863b08f21f141669291125e001432b950529d20c1c18280f9046600b415a8f3503c201e45d0404d859a19ec9489177242244e4956888f05b21b4c04c800516b6541420f94e908820c1c6fa8b3280973ad46618eb0808317a445983d0803b130c44a401b8cf618ea00cc6670d0d001600d8067000a4c7c025804d11d6006400e8563252900e68ae8b2a803f0b0c1b8401d803600643a4804b009a12d479e401b8036154c00d92950031006e0ae801900360f3c0268019000a12ec028801f0a460074381858b150e1d3a00fc0190afa14b400c80050976166c4249013253d007600c8005097626dc2c385472241006e002806500d6007200cc9b50032006c020806700ca06e4002876f00d2) (ReplayFast.packedGroup 6 0x13a404d41f5a3061fb456a41e183be2dbc586870914ea0f140fd8b71003e19ec3388b5f02c22da4a21910507ca02fc2b38655204a2b44160834b22de460c61385e90fe6287cb0d87e105360a420b0c3c503f61f34218886310ca20b43c18160803f077c53a8b7503c22dbc3388701079a2dcc85788a521fe229c3f8801f166e159c2fb886d02e22db450f91d913020b4c5688b2b1619078653a8b75079a077c5b787010ce2258c4b3801f166e438c45388ad0fe2208c40881e115a21ba41a9871f0d8a2cacb2e85af143e2c342f8824b075a0b4c1c4815d0a6a142c1fe83e101ae453a0f0ca7516ea0f340ef8b6f21c622b440888a90fc2007c59b8b710ce2027c1d482cd17fe2da40f08a1f053a09fc58681d9086e0e220f0cb75003e2cdc1669507291e0a6c21b41df96e2078453a81df16ea1be41308ad12baa229c411965d0bd21be425c8b5e83bf2b440fa82610e262b4433c865903be0e64af5820316be11dc1db907d0ffe1b3c59b91d92c060df20efc35316e60e740ef8b6d232a227c4088a7507960fe20efcb73073a19641a986e90bfa587ca038b5f0b8e073c0ef82c304064ac444c88930fd243dc17386c30f550b0e1ce83530e26163c1b68b37183247b2130cad116d22fe45ba870d04c22db4b068b73073a406c44490ff256109865fc8b7505862b44586834d16d209841af85371d563e9a161cbf916ea2da45688a7504c221ec59b93e10ff2208c60242618ede11e45b941f5943e07d45b6835314ea0f2c30f41f58bfa194c39094db26f6543a0f0cb7103c207d45fc8b7483eb09846158b7283c309845b9865503c230a45ba41e18e2609845b9809f003e0f3c59b82cd0f0e0ea42dc84df03c207d4101426185862cdc130801f16e909861618b37013e098438986b116da0b5c165952916190b5e2ea85b909be080c0b292150ae24ce2161c09f04c21c4c3588b6d0c8e1b9416687870b72137c101857105ad09865b4826105862dd400f8b372202229487f886d2a590b0e04f870d04c23aac29b873116d21b9433c857705861c64ad991f9166d0b0e5b48b0d1836049c1e38e2b0a9a38ea130c7350acd007e1618b6f072e29d45b982610c82191c00f42c385860c042f685ef003f2db400f8b70872f0f0c1cb86f914ea1f949698ad10d860afc04f83d317f10e5e3a48369165a0f0c1c78ad117f2158c38b82030f8e261c2b784df108643845af43018df20f0c411965d15a20efc00f8b6d06022dcc323826114e90c0641186f90786597456883bf003e2db4373871b0e920da41808397165a0b2c3e384df013e1be475583d3a4de080c26c8b5e877f1be43a48b71216226b44548b73106e2bfc5fe43018df2208cb2e8ad107861d245b790e3115220dc1808b7115fe26b450f8bfb16e50c0641186f9003e2db47b2834910be2dbc33685d303e61d241b48b2d2cba2b441658bf90e2e4562161c6f90786229c857867316bd007e1e182c30dc6027c3788ad116e60e3c00f42c386d21d241618b6f072e1ac2161c2c304060f0c87188a50fee43fc18088a316e50b0e1e183690e920efc45282c307a62dca161c3c306d21d241c9841321c62dbc1cb86b10dc6027c56882c30df218621dfd0ff0ac62c0c5b943018e920da41df8b6f0786438c18088a487a70efc8718b6e877f58341cbc71516590c063fb90d30ac6080c94186c307b2495212fc3d31419080e18e8bb104be0e341018b47060229ec571436d87820fe42b5880a86030c745d8825f0dca393418e830117610c7612f83b714620ed4571820300c62d1a180d2b7151d097e12f8a8e851f0f045f7425f84be2ecc1018b470cea0efc37c90af114a1fdc9f0839715c5097e1018b47077e091c1808ae3013e0a3c5188391053a4cdc58b82cb063a41f45d88b030c9e097a18ec71114620a741018b4707221cbc1df8baf056e25cc07a8f5d17621d0c9c8875b1ec620ac72d81a71d5a28746ba428f84062d1c1478baf12e62ec42b28b6b095e2e12147c30115c6027c1018b47077e41f45d8856716060e4c1478a21016a227c5cf8b1710221c6427484eb2232085a180c2032b322d1a101ca8f0602080c1b68ae307b619541a9831d20961d1c5d586c70d9e11245d9960310b20eec30f8a31080205fc8ec444986da2b8c1a98448863b080c1ed836d15c62a3c3b78bb30d8a0c7451843db975e080c54782a506da2b8c1a983cb0cd60ff440788372c6e15945b5436d86da2c5c1ed8bb3151e0b34ab78a31053a0d4487388ad102256421edca8f06da2c5c180809f040641f41ed83811462090c4f88baf0aca2dac1a88891175a1c3433e8df3101e56421b6c2cd013e080c1808a8f07960db4518829d089e41f4388946f29820f8c38c82b70102140ca4e8f6a889f0c04166809f1766113c1c481d90df25274b39444f97662a3c1b68a31053a0f2c37c95d5115a204421bc18507fa0d24550436d84062a3c1c083971765080e1808bb1086e113c04f9211291e05b42338b172b422ecc1b686e101e252440ee8203064a2732233c437089e523c0b6898117560b3404f824b17620c04547830f2ade0a3ca4f8b9f175e175407886592922077413b86f30fd5113e21b80610acd10de5d88a310c9e2a3c1218301053a0e7c436889f1022387458b82d30796097c1fb835315c510be918885a86032a3c1d78bb10dca)) (q (ReplayFast.packedGroup 6 0x198402a80b509aa14dc05780f1016a1c5c92586610e5a1aa4047805707d636f419084392859015e2b19021205e058a02ac7170e5a06742b187410f8a20ac07886e0806f003c10e83b70cc21cb402a876f0d3e00dc29b923b282605340a98717116a056408b8057207e041c0ce411784920b54aa2827680af02bc05a85370e2e492c39680f100ae00a408b86cf0ac6058ca03893508124e4c1398a5c82c716542954117876e198439686cb06861bc43fa833b267a4ba42074057864200b447183ea806f087402a869f001e0edc330872d006e22d490780570146098409680b189d203c4057821681470b2c04f93f912460cbc18340578d3e19841659507076e483c45a8563013e1dbc396804700ae02c41f58117105605fc38b80a2822f0fac16581c10522067482b907100f2182c103859305f63652058d507030e064c7984057832e39ca023c3eb112d00de10e800f00aa1dbc34e869f006e011c0588057020f1a7c3b783b70cc21cb42b18741030e20acaf882750e2a0fac11b9077067902c61db90210162041ca1281932be200ec1f5856504922c2c89a833c820f158c2c98107198902c681087170162118429386df144902c62b185950e2e148c29285650dbe0d0c058833a808f1a7c34e876f076e1984396842b27424a6c10a8563008e06742b280af0b2a331481081070e2e148c29289190816045612484830c75041e17d8ef91bee0e3c73d40b196161c5cae04047876e2f84330872d0f8a10ac2b1824b195a05dc1f58107008e1bc414080a385f6164c79c4047847a0edc0c3803a806f54342b1908f043a015434f869d0ede003c1db866104aa1cb402b831301465094645814907d606e406580b30aca00ecaf88b9d0b622c2c83b8595006e088c0468f98806f088c14b80470aea34bc22a80b11cda3d0469280371ec502c622a80b107ea132c7b740b19a32045467840a380aa087434f869d0ede0edc2ca8cc500b23d641fa8eb50b323ac202ccec11d7e16647614057843a1a7cab5800e80ab003c10e83b70cc20ecc9468563029e015403e807f274211b423585ff08c206e43558d2b00ae058c1db928d08321cb433086ab2122053c03e81b91daa0ecc9d08ec70ac6159482595cf04aa0c4c0ce945700b20fac1f78ee280b339542538d2b0ad23b54763948520be0cd445f87a706aa359461980591dd5015e69585691daa3b1c36786c704aa00bc1a180b109ae009c0dd86010b2e047480b905f194e0b8472a8df701463a4a02ac3b70ac6412c1d98055085655fc08b945f1a56015c0b1d6030b29015e1d98055085655fc1db904b047a053c10a8017022e517c695872d0cc24a3436685630aca0c3c02b819d194e32b43e2802d01de34ac2b48dfd179616547ef859120be13cc61e87af0f46043a02bc2fd015e09940c38c0d292e015c7ef859120da24e208bc14f0aca1354a554055829e045c02a414f87660edc03b82b301663eca08bc3b7251a1b3c363856320960ecc3309603202e4084a838371210e05fca2f8343029a165469540558cc21cb402a863b076e158c2b2904b251a0ecc8d496090d560ac417f860b029e0edc2b285632afa4a343638116829f1b3c363827d029e336208bc0af0326120c20485e718ea0cd47b04055876e4a3436786cd0d8e158c33085652096573c12a872d0c72092c1268249018a0154158945f04de0bfc305814f06860d0419d83eb081e30b40168591022e250c91d8c771081053e0a48313029d01561db928d1f4a0b9c13a400f8aca0b5c161874907da08741db86610e5a003c2b1824b2ab655bc81082d90d9e05b40c3903f04fa0acc34f869105621a642028054801f0b0c3a4808d0ac6080c050856f130e210c23a854509ca138c36186b50ea2229c41187f10df217e4468967310f2058c2cf8455129e254c5838a6d098e51b429a8351001e0c6216bc2c30e920fb41d9911f06be02342878f9a8587158c10e83b70cc20b0ca42867b179a41f4a358c2d0aca1b3c16b83e485cf064c62d42d783de2ed480b950702da0ac40f6802b09050b0e59091e72ab6533c1af83c707da55ec810429186b2078c4c74207840e589445a826105fe013c27584e90166049213fc3b70cc21cb413084eb102603c2130c717129108762b18203076e09845a6824b0ae21cb4090821d02fe064ca478389207e2ba436a82d32592237c4fc8b1d06c20d2c41f8ba4843b0edc1308b4d024215c4125827f291e0e2457482d3163a0d2c10e427f8aca028423a857102ba152487b8849208a2e22130cb890aca028443c90472089078633f81e083eb0d4c56241e18d0610b20efc80d0de24b2a0b0c565014101b61e0828f154e202c35b806c814329d405080bf16bd028600f82a516be19fc26184d301423ac48788d78814348e488590911ab9007e00f816114ea2dc40508ad103be21ecacc8b3683bf2b443b78b730336566495b8b372a72287a050c01f02c21c4453a81df16de2dc404f8719059607843b78b730dca4adc50f953f0c122cdc5b6839305ae17b48ca8b6923ca02820f0c1610596007c38c8a7503be2dbc5b8887b166e1bec3df8b7307261b9495b8a1f0c120ec45b686470bda16dc8ca416196e2007c33d8a7503be2dbc58681e10ede2dcc372835114420c6c59b8a1f176a1c241e281fb16be05845b4870f03ea2b44aa58787291e) (q (ReplayFast.packedGroup 6 0xbc3c480090e5a1c344a4856524f20edc330867f0ac6027c02a8381020e09d4085819d05f20272085c67d0e1a20aa083c009076e00bc0c3819725b2261419588d480ab1c3404f92f5247208b402790a501ce0154083894924f247cc28992a2820f53a43f54103898a0282017c67d0e1a0edc33080090aca003c33f872d005e040ca9285e708c2501c912948328ba560a081c0b302060c1418187eb0dbe065c1794103a8a2072413b40b3864a263a017c661001257fc04f800f0cfe0edc9c8867d0e1a158c1c0872d03ce377c4a4882b005e0cd41928985031e027408588ea813b00241db883d0cc2063c0cb867d0e1a1594007867f024a13a4205888123e6177c262846b127500be33e95252d021882004c661005e0274004867d076e568c03088e30ac602cc0f7816d02060b644ad8590820719f4386837c81671984017809d001219f436b870d2b46238c2b1800f0cfe0edc396876d016640fc86480af030e46f498289390bc102ce33e870d00c2238c18492390166039c08e837d03390026017809d076e568c12588e3001e19fc3308009291209f40c9818703de48e496c812f11d50026017809d076e568c1af80610496238c2b18369001e19fc12a87350e5a040cad3838902fe061c0c2903f238608cc97a92390fa24254097854119062f2c0838cc500b22af42b88d0d1a6a0b8400441078cfe15a49c8904b20be3b1c76a82e115f23c0a081c6cf0daa1b7c0818107005e0edc3968187207e05fc3308747013a189c007867f00c24de4ad188e325ea48e48e187d1025e25e444084c50a95041e33083b7013a003c33f802f00c24de43a395a303de3eac28f875b110242ac26284710cca123c42785a30b3e15ec5c14103813a00bcad183b711c61cb4971807700f608cca12812f207e02bc0c381ef018a23aa07dc67f054a0f42058c54908ea0282052cc7129e60fd4a7b409d805e40841db872d013a0a6c0c3903e813b00bc810802f00c2158c007867f0eee165407a817f25ea48e43e885411a5500be01780918ac6080a047c4c50ae2167c823887880ab03ec082819c805f0584007802f14da00ee2b8844c806f1134536402f801e00bc23a87ff14a900be33582a5048e15c4045400f843a003c01780370cf61a442b182230b2a00ec46f8f00807719ec1db86910ac6165494686cf0d8e1a4c15886790cc200ec29b8d2b03264b2408b834280771b34363867900aa1494295820d08be3f9a01bc6790cf60edc312944f25b2180401b803b0e2e158c0c3859520420fac1a3833d0dbe4e8a02ac7170d9a1b3c77d93a30ac63ed201bc3b70c4a4b6433d80370077165c0c9818720420fac0d84037876e189405780b3289e19ec330872d025606e42b18187044616548108037241e03c4130403787d60edc01b823507e500de0958367181d00be10e800f006e00bc01d808f025a0edc330872d0122015490780b104c10156b0d874102564f3432e85630aca003409683b70cc21cb48478055015e029407889050e8a57240818267047e0272081c72d0c7651dc0c540a58056045202ac3b70cc257c41248054813b09d413b92e9016602bc1248379009e03c45d34091805e087400780370076023c00682b10d4608c41d9956d239d023e095866113a21aa435282ff013a04ac8859091025a1c5c1db86610e5a15942b187410446023c28b86cb0a0e13a4237837903fa18ec4598091013657ba047c3230e82158c396808f0b5a0162047c5070dc225bc1898410807700bc01b800f043a198401d86a90d4a237c4e893f90a6e0edc60385630e82331417d8dbf011e22d40a5805905c237dc77c408fa7f20edc4e88c070ac60bec2b2872d0562095405181b302620d9c0ce8103265230340de403b805e4fe4007821d076e1984396803b185a158c17d800d0aca017c05181b3026206748d8937d011e4e84607408580be4c7a01dc5630b2100be01b800f043a0edc330802f07664a342b286a5029e021402f803a810b0edc9468563029e19843528565010a30b4a8b84d50b22117426b4085ac360ac433083b7251a1b3c2b1856507d640845da901711b600ac04d402f806e08743b78565005e01fc03b82b109aa532201dc6c70d9e3eea017c21d0ede00bc0c3902127a2061c0c98c94805f087400780370ede0edc2b1803b008e00bc38b83290b260beca3e8f38805f087401b876f001e00ec02383b70e82158c2b2802f0cc21cb4083819d10562ed4391840d013500261d1880110061e943cc80a5001202140888d38820f0e840a881ff1ce603ec17882ff04fa1a8c3c88379081611ba023d2c91c5a532201dc76f076e1d042b185650cc21cb408383eb067a045c38a8b0b041220ac02383b707d600ec84885950446365208bd0770c0209f2083c76f076e1d042b1802f0cc2095439695ab05a640845da903f202e05fc0c282b30d4642440ad804f088a015c38b83370b260bec6628059192231dc5e58d0d17ee2e8c6df405785a61c8c1a181c300e100be2b2872d0cc2015c2a0924b0a6e589438b876f005e55fc2b1826109d213ac1bc863b04fe026c01191d507d64052017c66100ae1504234924b0a6e589438b876f076e36f41f582d3068600bc0e1901680af14dc38b876f076e19840ac80570056008c16a83210686070c80b83ea80af054c0ac807d24764fac29b876f076e) (ReplayFast.packedGroup 6 0xa9433484c30f6215ec43987dd104e427caa44039872a121a00cc809051d003e01c82cd0752027c18e801920fa01bc2b8808b0162041c0078114820f1b8438b84df14b203e2058c3a9013e41f42b8834502ba0442045c03900320ea404f907d00de211440880b116420d44ac881070496022c54c41078752027c83e80d987da420a058c039003201bc1d4809f20fa0c7487b88492696594c42287c10ae20b3438b8a9901f20f2c0ae81b5017e2e32045c29d147501be18e806f10860f3c4c3406f863a00e41d48019013e41f404584e10d76161c1e78565014202c4004815d23aa0d140ec8a8d0ca22e4a00cc01900720ea418e806f178a0e0451b8a95056e0a742b8812129823ad4053d425031e10ba037c01900720c743a483cf0df2042c5fd8bb7146e16943258565014211d480f8a94807300640378039178a2ba40048a370d8a2a5201cc00900de0c7401c8a9913da29542b782de807300e4004806f063a029c51d8aed07360a741a9857107960fdc30f880d10162eec41190d30de2406c2b28ba9014244fc26f86e0814f0c742b7803900120f344c38843014e041c08b86f10aca028489f91bf09be1aec37080d9145d045e1e6867506a61be438f86c5110e4bcc51985e90bda28d425c8a26820f0c742b783cd0012280437c80d98aca194405040a78d6a022e2b2962f014100e6004806f063a143c01c8aed1402295455c856f0df219d414481f303f62b9c04586e3020e1594ab3408b90a2221cb238df68073002401c8a9913da29941cd83de8073002401c8b210d8a283201cc6e90a1e002432a808b0ade1b14428803925e5022e1e28a3b0736187cab981df177500e637f82c100121ca404587130aca028423a80a701b21b149408039146903661e28a3b184e2f02053c6110cea169a045c3c50116184430d86750b4e28ec5f5861f1775022e37f83c50582022c51d861f184e2eec5f58bc081171ba43629281110e229c2f487f1165629f4aae8a3480df00641d7800900de1dbcb0185650142143c1af808b1402295414e80f52ce23b1a045d5fb13da12bc513406f95d20d4c0048a3707360ebc54a82b7053a3d4494d90571d590066004831d014e0064045816108ea1314037862b0cb64754519881b152101be2428571089a01bc5488a8d0e1e0362045c3af0d0619fc15b8019014e078418e808b0aca0284262811716f20d7c28785711ead045e32d86f1056e1d743ac82d9298632f4a70920d080619bc0e5835f0a1e531c7aa80770e0d022e341867f056e28cc5728a9107360d4c33582431ea20d7c0b094c10ad2022a00cc0a70cfe006460a8a3317762b943628a908033029c00c831c822b15945ba41118aca02c200cc67f021628cc5dd81610df20aac322856f098a0062085c3a91825029e085867f014e1ddc39b40a782c20c7405385f50dce18fc39484c508ea1a0c4f686890cd621dc4348823048251b450683af28dd029e15580a70cd6090c0b0863f0b4a1ca423a94af2c6d029e15585f5014e295404f83a9059a058423a806f0d122a3443a870f0baa03e48698b7e82170c7433394b10bea22a441b932d02c1041e37486e715c903ee128816d070d02be2b8857b167d0276ac491be80ab14bc73e40418cfe0aac216403587d60234771402f91aa06c49ed890480270924a7d400f840646fc5d4400980121984007867f00261ddcaff401380120edc00986d5005e078c992830b032e2752017c3b70012004c38886d50cc21c3caff87550eae00bc1838185031e04cc0d7402f8cc20024aff83b700261c442b18381001e19fc2b286d51792079c2f2802f0c0a1c3c44084c50eae53bc80592310576137477a804101f60272009c02f00120edc33080131b920b2c14880350456045c0cb830a806b0edc017872d0012159433080131b92158c4a4829120ee18ec206848300460832009c0090e5a004c4a483b7116a0b2c017800f0cfe198401a856509a6524402a85632bfe02bc0838ef30eba4f6c1a341078ac6387a057c8b50cfe02bc0bf910b247609ec12680f10b22028c083867f0c0a3ddc07d9000820f15ec5c18e35034639e2009c00907020f9400940af813e22cc0f39027047609d204ec3c51ed1004e0048565001e19fc2698055006a0edc2b18381013a004c31281e7247253a42f2883d025e0c4204ec0090aca1984007867f09a6015401a83b7013e158c1c0872d10561f6468a8271132a067202ac5650206003a01ac565001e040c017800f0cfe002401a81e728c6064c2b28055005e003c33f86050aca03ec2698ef480ab19fc30287d309a63de201ac009032e0edc007867f006a31f485240358cc20024aff83b7032e0c2c165809f06064614007867f005e16a42b2900b186222cc21484530dbe02bc14c819305ba0954974840f00aa00d45678afb0c1d00d604e8107006a1f4c6e041079e1603ec793409d9e9a03ec7974035806a0ab47584055830e064c396875d25b201543f788d480ab146c46a402f876e00242b2800f0cfe1c3433e802f2a4a179ca038461244a520ca2e96812b0500be01787890cfa1c3400483b70ac619842b2800f0cfe1cb402a920f013a377c1058275045e560204ec0090cc20edc396800f0cfe15942b1802f0f12015490785690e1a252426f809d032609ec12680f1110213142cf884b21a644fc101409d801e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8ca8387330aca251c0ce861d061608d434b869d28a600ac03c81c524da48340b180d908b500ae11a86970d3a0b34399802b021a093c231926c808f1a74347807d059a063c023830680fb020403e811b0eae05c404d411bab7a01f206cd4f707e24b6c6ad409b81021c4404d82cd0cf60134399948f071218ac03d8ff712be11ac62d94ef042a067204dc0810e220b34364811b263d0206399809f059a1b2c03e854f09da441c10081730d2e156c00d407d809a027c03e4057859a027c02b804d121a01f683e856680e30b3404f8bb500e2077437a949080af03640408659059a01f41c480570e661a8c4a8948b241e57c40f1807101ca0604027826120160c1a040c2cd00fa0e2484180570392027c399808109a2051c4a885590b2a40bc04d852309d225bc861414780fa02042689369059a07441c440818102036606c9369059a01f41c48057013e1ccc13088050166070c0ed814683870c542b340b38e6609841668389210602cc0e6814782da03c206cc07d01b10206399807d059a0e24015c68f0d2e1f144a8869d1416156426a809b080a01fc0c2802b24da0c2a03ec07b013e07641f6925b04a2093c078863900ae0b340b4802d174e0204074807d009d0206128824f24b605a40168171013e076407886390102159411185950ee63c02040cba70b2a088c55484d480fb05e44628235060d01ee16680eb035a588a02bc2cd013e015c040871304a2093c07881d9049618e40f6807500f601f492d81d502aa4ad4a7e8ff72822056c0b4802d081e14641118f0080fb015c04f81d907d9015e0f6807500fa0b3404f873321060e240a381c307da043438b80b310b6015c30081810d3657c4afe907883870b3403e8075028e070c06c4147859a0e2484194f5028e216a0f6c07500fa0b3434e869703aa0544086830b01b201ec125824f24da127402f41d58236216a0e2c02b00460714241895083930b340ea93cf060d070e0868efa835b08e44c54141860e0c2c11a940e821b0d641ad804e80670114019810c8003154c7da8000822b0b646654029832606b412595f1028200a436a838903921dc40bf8c5a805307240d68275049657c40a0862526a607b408a81c3210e0a8c302877103de00a20e1d48f030a07b208ac24b2be218949a982750e6617a40fe82a30bbe421c0e1809f291e1e1c082840b022907f60f6824b2be24d4c0ff81fd040f0614a4741ff835a050412595f126a6077c5ef41ed849657c49a982750c4a072442d9087054618140d6814103da1dc40f7800683db09d49a98625049657c40e4885b210e0a8c0d6814117be07f40efc39d0ee2001a0e4d353049634fc13a93e7071205040e841ad849657c40a0862526a656840e481df0daa1c3c3ab870d071214ec0f681ad13aa48c20d6d36f02f2216c30281ad17be001c1ce81fd95f24e7a0d6c1ef1f8e36340d68e2483df371407a41ed8496077c31281c92b421b541c4870f0a761d5c0f694ef15b907b60ef862503921d5c62d41df8c4a092caf881412bc907460b88566839710cc7c841c9aba6487a0e3c30306160b2ca0741c19bda33d46f88dfb16ee379200dc72f003506f676e89b11dbd06ee3bd83ec836b0a346cb41978e2e03e20c6c2b7031906469fc81b30339062e1dc8833000d060e2a7806682ef097c50b4163813e1dec4c2416193de1b420adc49f0f9d054e36c8382828b1cbc13841418e6640fa09cc44b084d04ce31b84248263060c030412d84ea2d8a08ec1511ce5010e021883a822b05b4016410783ee0e1416d922a82031b1c19f40fd932a071c91540ef9c5e39dc0d18fd881ab04bc09a84eb02021752024ccef0339001e09980071da900a676a8179000f39bc0038e27033e00a2003c0071da900a68788d8e80230a1c0e84007802200340038fc51f8216647e4401182fe39bc0038fc9034e4ffc6c740079daa04c47c981331cde00a428681910f9637340a091551f7a01249f28fc1000e00442528d26800f3e4c10d8225045208840838f431ece3f2c78e80071f6d00460088c231f6d00a676a802901de349c06a800d1f8100a60148d2701df064c76a402982623e4c7e28145026639bc76a8149025a3ef428d80fd28564fe401480ef1b9a1ecc7e08115091a3edc08e81070f1904869fc8121132904b60988f931f8a05142258031009204b484687a7026639bc76a87c3031e3732096c1331cde021c0988f931daa05241128229020e3d9c7e5812d02723f02098ced502a604c47d84153a84a49da0a7c32b045e172c013820a826304c46c78133034a39ba099c17f1da904c66458ed4825b26947db4125a5b20672020c2550081041e7c98221020e3c72090c261211d03f622a80fd0f663f02083cf93196e086c11282291e863d9c0838fca823b01248fe8fbc81fb112c2288fbd08063eda003c1c30b7a32dc07e80071f26516c7d8811d020a1d3473781a11c4d047619685d881fb16f41198cb701fa4ca2003c0071f8a05141a4845101de008401481c30466373417a937b03da09ac2d8811d1f82048424286a082433bbc20d411d9a4e070c0f685b126f609542654117828600cc22a8acc822b1e2c3e1411192de2652085c2370b7e511c76c41079db200a413640bb92de0f9204bc0970ab902c6911886e81170f5423b858502ca02ec35f86b30d721b041b9406f817e) (ReplayFast.packedGroup 6 0xb4c1c24307858e001a180c2cf085907b621c894282b311b40ac804e801300240f641df8012077a024c009009100e6004803885ff002428442fd80122c0217ac0090c450bce004964085e300241ee42ed801220ca0cdc009033502a600480a885d3002467742e78012305a170c0092c4d0b7e004876885b70024a5d42d7801252fa16ac00914dd0b3e0048a4c858f00243b942c380121dd2160c00912e10ace0048b088563002459342ad80122c92155c00915450a8e0048a5a8533002454f429780122d02148c00917210a3e0048ade851b00245a9428980122d52140c009178d09fe0048a9684fb0024534427b80122c4a13bc009151109ce0048ab484e300245e9426f80122d72136c00917a909ae0048a5084cf00245cb426580122f7212fc0090771093e0048abe848b0024578424380122bd2120c009141108fe0048566847700245b24239801229e211bc009162108ce00489f684630024522422f80122902116c009145908ae0048a1a84530024524422180122aaa10ec009179d086e0048b58842f002458f421580122ee2105c009178508260048bbe840f002457541ff801228e20f7c009169d07460048b8a839b002437b41c981a645820e2c45708b2346a0c6c5531989049600481250ee6062e7718f0103523952092c1b1035e062c4ca812483174fd4806867b030300243bc409790ce0324273809682ef002455c8ac52a522baa0b2d0f11afd046600481d0813b1cbc47581b111c21d5c4b540918012046201dc009031500de0b691d880331d34a6a400f80121dd40c64009801e00ec00c8009146e00dc6158a00801f159405080190012158c101800f011e285a01dc09d00120064517816506d2024401d801900121cb41e18987108606042b280a102ee58bc26f82608303006400480371401059600c80090302285a01dc1c9003302740e6801902ca00ec1c88565048a158c3968203175202848e6826109be0f043fe4165839a006401b8aec8077158c0e24019813a00ec2b1800f168a080c01b8ae1185600645d2403b8ac6003c101816503de15940508c2b14da00ec5a64165806e158c10181650caa1dbcaff8ad9037e29520b2c3910ac6080c00c870f0ac6003c101872d03fe2e2404f8565076a15b405084d3000e12f47df87430eb220ac0b28e6883ff00dc57441cd8ac6080c2b7800f039a159400f81ff0df20f3c3288a6c83ff09141c883c30f761d4436181fe832f59c46b2413b856e04ea00cc3910ae2006206cc2cd013e063c0bf819701b102762b280a10a5e0274048401986de00620ffd031092102060408eb283fb2f9c13d41ef806e2b12033c06706f107b63b9870f0ed10426af681710aa20422068c09f24220344a4741db87261fdc87f8e490d6e1cea0eac8d323a2345a0e8c67f0ef107363a4867f0eee01020e4c009147507160078b5080c71becb2e403786a6018c2b28563001e02841018571035a00da0e1c3cb0b4106466f58d5703563aea031c1910386024416e929b27420d4c2a181ad001e2d34004856500c6195433d94fd20cd070e0c881c300c71dbc0048a3700c606045a641c386a63b1c0048563032a003c1018007035a0e6c50b4191830200240c881c30ac6105a0e1c35316a206b61c7816507822bf20c8c35303220c340c0839b0012285a0c8c57d2cc9060e15b841e8303158c0074067804e0084082806682e753fc8e88c7082c30b1c1e384e10b02059494287bd0925051e32f8f0c8277058407a411b8bd217d44598b1882333d141c9839f142d0436167949103ba0c141178bc881db0d4459140e9874e05e406c40e5952a0a7451b40e39c8e037e6ab81a71d85036616686c8813739946c1819f1c2d01f622a945480f719fc97a4071813e0bb4365405785d21572023c777000d000602b82cd0056011c77383891dce4da43998d2b000233ba019c13b0065015e0238f05059a00ac77383890d5a061418389e3281e04348e880ec808f011c9b48057009a159c0c2805b859a43d404f8733070a0e2498282010c72060c3b086ca80af00ac02382cd035a4da404f873300ae16ac5e48185070a0e2498281bb0c5618e412881d90306016a02bc047040e011c166925d00564da4166830500e2015c1bf86330232038ca8285bf0916159c0ad819118e901c6023818524b5015e16681ad16f9011e1668307035a00ac04f80470cf621ec02b8365201654144c0865900e21a9482e860a80af0b3418381ad291e54141b24047859a0c2c02380e30339011e166830b060e06b4015809f008e48448419505056a046403c934106ca18040ec94c51a56154c2c94047a1be0b3418394f5238636ea015c2cd0e6600ac9b4804701d606b403d8ad30712156424a8566808f011c015805703920b3403e8ff721060e240c28c5b25660b745e5800701ea061c7818efd1b8637f4688822708b201140698c3a80fb00ac0238c5b00fa015c235916701360be462d82cd05ba001c07a83f11b86359477192b31bfa23043d38799019e34440728187021a5372067c0cf1871026e8b3802b008e01f402b82cd06164fe42cb8dba808f03a498f905703a900ae03e80570056301c3b9402b808e1a8c02b802b10b64fe48b380a48057011c34b868f00ae00ac9fc8733030a037c475408187e23b3a015c07d0ee61594af3807d00ae1dcc2b18047059a)) (q (ReplayFast.packedGroup 6 0x2cc01b8c190ad2091c425934b0b3e289c22a8037016630642b482471112047c40887c11d12230c46380a10cae1b9429a89ed0796035a09dc0b30ae200dc123884b0b3e047c4088a37184a130c4f54127913e22b4819411f908a227c59740d98a5e04ea058c0370161035e25d867b0cfe0fe41fd870b0692089406b8a0d1386453c157811f220502c60589252817b00dcb3a40b3840600ee01d80b3006e02f424f8561024e29b450983cb203a227c40880d907f1049e1e081270ad6212c35e89e9208a27aa093c9e713fa12bc4ff40d986a627ea05ec0bd0aee15ec51440bd8166285c4f681db10962fca01dc0b3006e283401d80bd078e049c06c85770942233c7688edf1e025874470825f0eae027c4424127817a00ec50680b3006e1584093886b031205747008ed1112615ec82492411429049e50683c7017a02cc01b825f07ca3b2205ec0b307ca28341e3803b016602f489680d90aee43a205ec17f0fa900ee50680b3006e163c0e7825f00761d7405e83c7225a386c0938a191d8a280a0e7c1dd013e073c0a28a0d006e0f1c0f18127032a386a0f1c58f016603620eec1cf0b1e2834059875d0c0e036450692f30ddd073e04f858f141a1cbc0e7876118361d742c78569006e37f4093826d1451073e50681cf0eaa456a0e7c09f0b1e1cbc60d858f141a02cc1e38def024e0366a948a18817b0f1c76440b3806e016c05989ff0af63a242b089fc816705c405983e325561f540ca92f30a6e1a12059c6ed006e28343eb86488163227c408864880b705c41d3805a80d3092c3998261016607740784037806e02c411f403780d20e3405e82cd01b2092c33188e30262217401b90f90c5e078c0ee802d039e00fc6218787080e4dc20e7c24b10ba078c098862f21f248443318981291e1ccc163955b116a442c00092f505764dc44ed818502c5036603480bd01b201340c08153856e039407a40d9817a0b1c0588069073e0e340a9800101b248ec17d859325e6401a0a9c0b100d20e7c0a981cf0506290a0a9c39f147615bc5948a36817b01a41ce839f00c22802014c4c9005102c62b080a101620e7452a84af15b102c60588069071a05c41cf948f00b628ea058c069071a15843a480b102b602f402a8b68817b05c41008569216a0eec05e40b1873a0e7c500874900d202360b8902080d302c4034808c816302440348bd907262d4437c86e51676125c2bc80a124e6057c3238b4880d30244034824d17b202c411f80b5893e06da034cbd9049a02c41c9838d0cb202d4009867b00d21c640a940b18162099405040b197b20e4c0af8613057239ec0588b4485731584101424d85720e4c5a64153813e19ec034824d0ba901a6275806902a509360af8a6d0cae19ec1688069003609344ad8b4b160e465c5a442b985720e4c2618b3a857319041c98a6d2b2a21d487f86e52a790ab6a8283f2839309640e44111a7f2106428a81108533001c70d875d1c45019e32c872f00ce006a141c57d165109c60c78dae84db3a242b08b68848f434c87f8b2e82fb05ec0be8624838b478cb2b91e08273311c0e281391ff909160c0926a845f37d40e6421d9c8a3abc0d28d5481cb1a0c07242119dce0ae431941fb832a0e220e1cf9b1b0a06ac70c403f838607ec297803e83f700fc388870f0daa15dc0fd838d0422401c3b08fd7070a493471f81ab1dfa4dbc6d242118daa1c4438787550eae3f541c2924d1c7606ac77c936f1b4507ee01f857703f60e9c388835f0aee07ec108850f1f4d0846388870f0eaa1d5c77c912d02fa30720fdc0070eaa3f0a0e1c70f0a6d03b61d38000814f484c8e8838a807f1c44386870f014e1c441af870f0386091415683510e1a09c436a83c70616509401f839b045e0a64108929703f61d5c79f403f8e1e070c3748711055a0d4438682710d8e562c076880d045e1fa4a5e803f04da18d410e41c385061c3c0e186e50e220cc43638247061a562c406880b21fe1ce48e490190c7a4b2c501430d873e0e74501424783861c3c0768061048e2da2185cec70eae3aea141c70f0e22070c55d839d050603b636a83ab01da487a141c70f0dca1c4450692b714cd070e388870d0e1e029a09dc181027503b63ab8006814f0b3405382ad14ce1b9495b8a0f291e2604af680ed02ba2c645918b690ae248ca053c3a71b920f1c053827105320d440fd830b284a181c91882f31e75029e0538b69009a060409d80eda4221d7c09840a7878e0e9c053901d000e227c3aa875710223ebc141958b0ae203b2053c3c7074e37241cf86e5248e0d4444c889d113e208c3c0881128da4114ac885e9053629fc0e180a70615070e0e181fb17a228f433d8bb5005639d2185ce9f0eae3aa2132c39314da12bc923889d0f0209942bb8b3c84cb39ec2ce4247873a0e34372924711322274411878117b2411412382650a5e2b6a132c59d269615dc577424782e24aac6fb834f156d02c69a5884b21a643fc05841cf848e2bdc1d382c7039d091e1858a47048e0eac132839d060d091e5ab830d048e2a92186cb5704ca0e74376868d26ee2ab2185c265073a0d4c436889f102248d20e7c007062209941868393073e0e740c28b57148e2bdc41c89810616073c5eb8bdb0bea4592188c265032a05fc003830d87260e7c1ce8b57148e523c57b430b800e00041c98b568613) (q (ReplayFast.packedGroup 6 0x4a409d80370eba53da094c2ab047215c426282ef1de503960588129056d03660588029026e0ada058c131005203640b8813701ca02c400f84d314e639747bb81a3034e383404b8d78816300a406c813701ca03d43ae80b0826f05c41d5897704021d7409d827e81b304c411f40b1848a02c40c4819501b10076320801c8263060412281530756018409888e321f602c484882cd0fb61d8c2648dba81b3340406c821c82530eac058c02902524844ad08137003e02c41518a5714a6190401b801d8ae20072058c01f04fe4b540588a62826f25dc094c245056e04dc07281291eba3ab4083936f1c1606ac6ba4129805200dc119839b02520a8a09bc0292556288c15b925b01ca04dc01b823307360a8a09bc3870c6218ac3998e5b1eba3ab40d081a5020e28746a04129807e420c31881810ecd049e7a98e09035635ca078ca050485036605380c70d9e01d406a4029830200a2060c4c30af612da014c0d9005203c4060859102e2007c0608733255e049c09490f1227a13240308d2315f603d2094c01f03aa31d471b8763018e459c3ec81471a15049e4718136818314dc01f87651582049c0608b9917d234aa093c53b23a236ec264817c81b300a400f80f10a6e0adc07a829f140e49ac06c835f26ce2832014c01f03060b34078953f074a523c29d954b0b22528c0148dba81f300dc1d140f1a4d6007c01f8127013e1e1c16683a701f205b4078810d03c1049e935835f003e049c878913d099203d4a178ebd18d23e8c0308afa824f49ac1af801f03060eac7638007006e0b6a092c037088d025e8e8809680d30e94034411780b6056a08ac4e903d9041601b873c81ef08f40ac40db8e2e03da069c72f1455007e06980db003e082c5e28105048a073c58e410581a6007c10584471699036e105801f006e222c5c4403d806e0c1a00fc20b003e036c5d2803d09ea2d3201ec20301b6007c5d28105041600dc00383a70079041610582c300b600f65748b950fda192200fc20301b6082c08a801f01622ba200fc58f0e1e0f1c187820b006e139c398809f10d61e1c28f85d5020a05745a682bf248244c48248857113e20243759265203a0fec51b801f053648940f384a3093a00f208ac20b006e0f7c5e240db8416036c1018b1d093e2ba401b8115178a0f3c2be8127102240aa08ac49f15d22a5408a82451699045635e820a81b7080c5d2857715e5034e01b820a819f034c8e880cf1b75034e5cc80cf864e3b1a060c3ab0051004e182801319f63d7a03ec21f0391014e0bf8ee2800703d40928d2901a600c408a8ee324763f5c0aa90571c5a036c7e980531b2e033c3cb87930f2a1e7c09480c1036a050408b807d1b9e000c7174141997e087c11382191e3e3f6c7a385bd0bb6402410786da8183014c07a80d300620304150828b022e01f40a7827082533f4c771923b1fae16647ec412583263b8a08ac2e31f3503ae74e8e851d4e3a845bb8cfc81bb00dc95840c38422037477340a3898a130c11d409981d63bc2040ce830342390202ec0d3188100ce0ec93428057442c3564017830203d2009cead05f209d467f8e8704ba0892004c00900260fcc015900b29de00cc0a8811d002e23f40408ded1ebe017474e408187e233fc6f48e871d32097402ec317141900ce04c83f300560d7c16e800900260b64166877f028202045e5805d1a063ab46f68db71d3a034c460828504320c5c3d080330a6204a202ec03705ad00ae004801307e600ac03a835b02a2026416c934328fa3e84315863100ba00dc1f88cff1b663a1c12e82e5048101763998ded0356030c6ac402b80260fcc01583090146067400b8f5f07e2017467f40a38012004c1f9819d023a329401b83f104560dac722402b8056026600983cb078229b2015c00900264d0c04c802b1bda06ac9098d588057002400983f307e203d40c0802b06ce0f2c01b95bd079e09cc026823e805701dc062845a8013004c1f9814b001200dc1f880f519fe313c0158367046a2754743825d079608ca015c18107e6052c04f82d50056420c801932703b2028a02ec25d1d0d005e11a8dd480130fcc7568007002e0494004861c802f001c0c08d0318aa052c1ab814f0d8e027c74e93f327420d9c76984bf285a08d44ea8ecb1d16173c12c80550451004e7648eaf1a0a096c01b83f303c636e4009801705da090416c82e51f423a3200bc3f300264a6c9d081e31b723abc68280d300ba00dc4ea8115002e37bc126838f05460a84019424d94da0a844764013813e0b740f18db91d5e3b8c0c08d0501a6017462c83f3033a093432c89d500261894908826106ca09b40198def120a0cbc132426d813e316411382191dc23a7c89a832d17e209962ab882a84c30b747578d0501a601741ad814b1a6e37bc74f821900650936682825b044b00dc0ff41e39d5e341412d803707e604740ff41dd858e3b8a0edc0371d1104ee01b800681af1d747fd40bd8d9a576202ac0d7079e02cc3988037017a01540ed813b07f1076e06b83cf006e4afa02ac0d70166139c02a8a2e82770f5c1a98949140102f606b80b3007600dc18382c7017a283438b81950a6e4bcc77e40bd879e02f206bc0b3007628ea059c0b3040600dc2b88247114a228451d40b3806e02cc09d80d7088e285a06bc0d7141a02cc01b81cf8ae2047c408964881af) (ReplayFast.packedGroup 6 0x1df474987ad1d1d012e04b882080870024002805d008621ac287835f1c8e01648b380de8087051c00480050036158402e804311d64acc09a805f1a56016404e850e80870024002805d0e5e010c11e805b0022143c1af80588087051c1f2801ba6ba40340d7862d036100468d692e7012a078a002c009000a06541004005832a002401280050d9a1b4c2aa806701221b4c277818f09ce4d9400480250aaa1b3403386df00ba00441b1815520e24c7c0dc80791a3e15848a084f916d212f45148a7f253a0a42008c00900ba15840c9842b0396143c1a1967126f6004427c8577280e10fc0f0812c80230d4c6fb8705140500160088009004a0174397855d090211ec0c7801b000a0bfc042940b08561d2c0218e6b1f86069c6c440438776012c7368d8b1f7e372c0cf845501e60a6446f80431ec5012e2cc8e69034e361a00dc6d50e221d5c364824c8023002402e814726ba1db43c4900d040a1b54221818f032a1b241af82ff0a1e3e247c88f8f1f1639ec27b83bd162900260a38011201a056c3b6803f02fe01740c3818914be002409781bc802305fc02e801102e2155c397818507ca06240b1825905fe514c0c64011802206cc03a853b23820cd4066814726da0ce402e83e70e5e155c2ac896b12de02f417f818d01523ab47678e9d1ab20a1c7ce401180ba051c397910526ba139c410958f01fe0484a7a804b00ea430c0468c1126da25bc17f81cd0ac204c4a03855902fe061c0c4801b094e0634054814f02663ab46018ed11d9e3a746ac8d030af636b4008404b828e4d7402e8821220a139cac7872f1956012c2ac8171036e02d405d82ff0256073405e818d02de158409881e308ba501c02785c703ca094a025c14726ba017441084e729ea44146558151029e012c02c85592bb20fd40c6405d81aa14dc9f5805d01ee11b4a09814d02ae163c05295e3235223aa052c58f09ce1c3c295814b028e4d7439787c5014a576423f91ab02a6034407340a582a2163c8e080a480bb02dc2ac872f0a6e1c3c0a3935d0b1e01740d580b701d248ec273924b27d6006c0b88185026205040e681f1038e426c17f8eb90a1e25bc5f140e98a6e38c49f583770a6e139c240847f04261194a8b825f03da09a4068953b01cf073436540b7a476051c02e81ab0a6e139c2c7935d24964fac397886b2bc6545c8d4846503da23ac84780b701ce000415a40e784be09a405d953b039902de0b78201033a02dc69681cd0175017629b858f0c7248ec718862b028e14dc2c784e70c7215740c2935d02261c3c92593eb00ba0764094804f23be0534295944509ce163c387872f22ce096404f849f0606170c11481f080bb14dc2c784e70c7215740c2814726ba044c92593eb056a098c8e18249038e426c17f8eb9027a143c8cf805d04b103560a391050a6d03461ba81f907c902b6594821e81030b1c0778081035202b2066c71102b102b65388e76811b027c38c80d480d30b1c5cc4061a35a079a02ec12b009d00f66c28f9b0386069473381f71d8d000601e948f0756092c000802928de0504074810d01a203b2000c03d291e061c12583ab007a420c471806928520b7412a83690002046400380f910061e6440087a500c2523c4ea805d238602340738d8080bb001c08e80f500ba33cc4608cf6811b03340568d1080d300f4a47954b075605b40c2835c800300f4a47816d2a960eac000835d02f20b1c0764001875600f41258141291e05b4aa59083013e238c39983ed037601a4a65818703fa05fc0004061807a552c242823e807b00f412581df0282006c0848061047d00f603080a1048a00f40ef808d2ade1b5416b82e10a1e1be40cd90af114e1fc4411871d0bd2085c103815d14fa0bc40f9817c82bb085c103827f14fa2cac0f981c90411023601e86f9011a0eac12582d3268647641dd815d040611d42c385f8848b00f437c819b011a09848bd88932026091412e858d2baa2a02122d17b1126404c32683c90df249cc48d824484c30184050403d85020eac01e41df875600a413081df00c208fc01495ed12ee1b3c36a82d307760a04050899b115220dc988932d042a17a42f7865f2c220822130c2070756046409d425d85a64a5c1dd929e84b705c41f5425985fe53da126c2ff000d09162be80b0847b00fc014815884733f640d28da8846b04640204229828e08a40db40298cfe00a2061c67f0991003e33f800e803f030c00f402b8056007a00bc67f002d02d605a801e80cf019c00f40ed81da007a115c67f060107f60fe801e8037006c00f40018002007a02bc057003d011e33f804683bf19fc0ef4229976a007a112c67f0875087e33f8736809b013400f421d8e42007a10cc67f05f90846830801e81a7034c00f420f9416007a105cee7003d07b673a801e83cf3c5400f41e392a2007a0f0ca5d003d0766234801e83ab3c1400f41b7836e007a0e7d5b5003d0726a85801e836b57f400f41ab8f36007a0d0c87b003d060e33f92f6830319fc167417da2ea007a0adc76b003d0566883801e82a717f400f41518d3e007a0a7c69d003d052e34a801e828f19ec00f41418cb2007a09bc657003d04c6329801e825f1a8c00f41298d52007a072c6a5003d0366356801e816315ec545402981624bd491c82b701b204c4014801f01ca0eec1f184c90fa20eac471812f2122)))) (q (q (ReplayFast.packedGroup 6 0x44056800e80b331d48478048807f1a04a8180f5041602b40c0403d82da0944604403b803e08fa019c42b02fe0c2401e401f80120b1c0068561006600ec2159671003e00f6287803c807716542e44033858e0fb4019801f858e03d4111859507ea007c2158fa8806759c4016c22322d9007e2ca80cf0b91003600482ed001a4dbca0580951811003600482c705da00348e191c101ea4a6c625400d858e3024099801f001e0a0c10f4009805a00249b7800d009e143a006c00d006600dc1194033805a0bb4014842b000a00dc12082310ae208b405f805d1b09003601682ed00520024002804f085659c40fb8037073603c41518571053a049c07a82e71ead002601682ed0052051c0028acb260a4aac1af850f284a59c40f4802b078e00dc019803f001200340a281490d9e03841c4820b05ce00ec1cd8a4f0af60a3a01dc233046254241164009806e00241188571007500fe50e8137047d002601f8257001100fe0378d69033e37fa01dcc5d05ce026a019c0fb020e502c15e402d85da00a401692ab06be143c0198995033a4b640718ddb05ce3b1a019c0052082034c11f402d85da05b40b4805905b200b401f8029028e1db4002805b0076143c01985908077016c176816d02d2016416c802d007e00a40a3876d000a16448e8803306be064415690c2806713a416c803f0052051c3b6800505a600cc01d851b045e08fa02dc2ed02da05a402c8029028e00fc3b687cb08460d7c28780c9032101661768acb07c60d7c2878ec707c60dfc014800505ce016c02c820f047d016e84e93eb018e53ca005c21b001609ba010d23b0041014616380e4804350549f58553018e008463a40438ac2010a027c30f0055010e081800480771c5c08a902c805700ac101803b002e07440df827e807700ac00b8125040500ae00b803b000a00841b482ff000e024c0eb858f008600145c1802b1f39010e0108efd153610ac7ff8fa706a6013a01dc0050042005c1e081d72cde163c01d82f31dfa2a6c7ff8043098a158411d403b800a04ec03683b10075005e02880050052008453682a5002e060c0618561166a3bda028c051006e018c02d8065015e019c40582470405019e01b83bb07f207d4032c3bb006e00041f180b30a1e56e4436405b80c6014401b805b00ca00041f1804d01664a745318e9114c10196033805080c70144031806500cf02bc06e889321ee080c5838b3b083a1c62032c03f00ca0b7a031c05100b6051c372806701664adc536803f05be080c52a856910da22743c0859d0a6a14cc01b864f112a12ec44f88111132208c3f4835307fe0a6c15482a700e201d409881cf02522a4c2f4806280eb21b444c87e90c9e23e454188f5211a42643d386c309ca043c18f40718c9e074c16482eb0d860b1499d88e50f19019e0a3872f0002050453687d9079601c45638b3f06a602fc033842b1ab501c61e580af006e047c40881f507f1014602d814703de00fc038827b07c64db42c88001045a09dc1e5829d00ea59c4028842b051e0d4c7a94075800208b413b829d1d5e5414028828f2222481a038c00100e20684506827d053a02fc07a9091032d01c62bd8001007e09fc03882b1141a017494c824f0fbe01343c390d3046e137cac24071817e0f2c00083e305a6029c6ad96711aee0a740ff406f9cae10ac721405d817e0f2c16e835300ba019c215929b018e356a033c1651d75017605f851100ba54248788ec280bb10ac94d95da80b700a402d8297005629b202dc0290c8200dc082889f10223094536404f8ac2160a025c64109861102021c4c30af6089406b8ffe805701bc30a86110c2e0a9405f95490fc60302013c289052e29b426182a500de490c30b882f0f06493a011c2190556274c1214021858e046400240099cb238240cf8d72800b00142a98008802357b4b38820b03f50026002858f0ad20174010875d00120044069868500370bcc5c181db1d5500268788005284a00843ae87550b1e006c2b4805d0e5e00246a2890f225a237c0069365039a040401381cf041900862b080050b1e15a40108037256222743c0859f20c61672010c0050b1e0bcc00d805d0a863e9c7408023010a06540c7819300423ffc0038dd71bb234c411d82c12122321c2608355100d008e02e8efc804302140ca818f03263ffc0038dd91a62131c3db401b8036051c01095b7064a1c44002802b0022008c063402b828e055471692c920ae509401580791226084419985e680430014010801120ae008e2a78912804300143ae858f00ba41c406980230d09006e002858f26b21cbc1af94ef20ae004406292d90042153c00d87551a39006e0388b7a802300142c780110eba01742b0801380463bf2008c0050b1e15a402e837b00130bcc5c180370ac23a24755400580ba051c0048025000a006c021928f04f2004447583350026139cac7886b0baa05bc17f81cd01b608744ef943704be3312009c009000a00442b0805d0026008e5c18eab095e3e72009cd5f1c9e069c77c401180ba0024021804b25b209e40668147000a0c3c2b080250e5e00440639091012e03243ec807900ee032c0b98023010605bc09881410296450421081eb29b602ac106929b0026393c17992f3253a3e72009cc99027233941138cf9009e2f2c0cc81c101d6004c09181a3167228f2027c03100fa) (ReplayFast.packedGroup 5 0x3b1c8a4800505ee143a00ac0052826545c0284013800a0b1c0058dbb0006004c0a681d50a81004e0028009004a1584163800b1b76172439880031a56017c008805700f201dc1f5927701da3b1c287833912de004c29081cd036a10f2008c7310d9a1b4c2738922801700140048731058e000c848806100161584034855d0d9a1b4c2738b310032003e00d900680174704a298ef08013002c00282230b2a003c0bf8008801f0014111859521e20014a1282c7001e06540bf818f1ba649dc46f8d32801f001416380e102f605246e9400b800a0b1c0164009800a0b1c040818b004e3a0a003d0df000b001c13f800703a2000c0028203001200040df81ee801300ac0058003000a08fc003835103fe000c026800903a2562c40787e1253209fa005c00703de14040ff4009871a0022003c00706d200dc06e889f1022592400b4007800e004459d4007800e15ec01b8247101659240154007800600141014003803a15f400e83cf000600dc24c4003800e000c1014007803a158403980a08007007433394b1114a1fdc003800303de54cc10340078002003a001c00f003a0f3c1d88119000e005400f800306920ec410b84350429000e00e83cf001e007c1d88119000e00544cd88a9106e000c10b82150596057c0ba80a1053617ca001c01d079e003c00f83b10232001c00a899b11521f84000809f0e9217a408d88b3116a002c1f58221052a000c7cd8053197e02e403d806b005d007e000830f05e9003e01d800e803b00740198023003e00ac01483c703de01543728aa68047007c011803900aa07fa01cc01d006704641d880070232007c01583c7061e00a41f28ee30186000a011d51f0055007e00f801d006e011c1d88055074e01b45a8401f882a007c1398035054a030c07a401f8002087a00ec01d00560f1c019801f25e200ac1878176803f00740158039061e00cc00f817700560d2c0d68561004500e600e803303de00ac01b803900962b0a01cc60314d90076140803d0142158401980390406111c00e8b42807b190401980390e7a227c40884c5112a30940584033800200cc01dc23500a900ce0148415000201041354027991608e200fc2812832009c00f80430a6e0bcc08c8ffe804f080c00f8027051a023c05040278056009c0b08a6c804f028432184c50a5246fa00fc04f2832028c0508643003e00ec1f28033078e009c65d8725011e0aaa01dc47308ea099a019c2b104f60acc045827c803f0464add4011aa5200aa007c119045500361768009001a0b1c00f800f006617241748f60801f007c00482c705da00f400683ed00760b4c0b88c09040215a401f8059010a)) (q (ReplayFast.packedGroup 3 0x344477b8045027e00c40438455142201f40858e9680230014163800f2426004484892d900121584050800d0016165c39880030222147402483750b7207348b380d90b762842008c005001e001c00682c70716345c16981c50a1e3b1a007c005001a0b1c01a4007800e002a006c009032a001418382ff00020032005c0050012002c0bf800f032a0044183820105fd00460c7819502d6127c364400f800a002c004923b0ac20b1c598800e8017001400482c70016172412d8005058e002c6dd80090ac2004402f814d1a5500460028009058e004c04c8561001636ec2e4800300221574314862f002a34ac26a807f24ee) (q (ReplayFast.packedGroup 2 0x3f46a84003800a002c2cb80090002045c24f829307d20772000c005001e0da40048007001a002c2cb84e70e62150c163800118ea14340908e551aca022477e8dc301e6050c0b387b90f4a043a000c009001600840028011058e4b64006800f2122001c00480010ac2028400191671dfa03d406c8dfd1caa) (ReplayFast.packedGroup 0 0x282c70012002c2cb8001022e127c1f48003284a48c487881950aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31651 : (runProg 6 (evenMask 217) (s31651,get4 s31651 0) p31651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h48 h60 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,Z7840,(R u1 Z4 1)⟩,⟨Z942,(R (R Z5078 u42 42) u106 106),Z942,Z942⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2699,Z7209,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R (R Z5260 u87 87) u103 103),Z1130,Z1130⟩,⟨(R u117 Z1917 117),Z6410,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R Z7391 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4238 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1333,Z5411,Z1333,Z1333⟩,⟨Z2212,(R Z6782 u16 16),Z2212,Z2212⟩,⟨(R u57 Z3010 57),(R (R Z7487 u16 16) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4530 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1490,Z5707,Z1490,Z1490⟩,⟨(R u15 Z2414 15),Z6986,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3337,(R Z7681 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5129,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),Z6130,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),Z7252,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z238,Z3880,Z238,Z238⟩,⟨(R u32 Z1187 32),(R Z5288 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 Z1965 110),Z6494,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2904,(R Z7415 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z499 15),Z4290,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1369,(R (R Z5472 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2236,(R Z6828 u64 64),Z2236,Z2236⟩,⟨(R (R u60 Z3077 60) u64 64),Z7540,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4570 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1518,(R (R Z5755 u42 42) u106 106),Z1518,Z1518⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z7026 u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨Z1023,Z5163,Z1023,Z1023⟩,⟨(R Z1816 u103 103),Z6226,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7291 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z4142,Z304,Z304⟩,⟨(R u57 Z1239 57),Z5326,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2035 48),Z6602,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2927 57),(R Z7439 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4354,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1390,(R Z5540 u103 103),Z1390,Z1390⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6907,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u110 Z3196 110),Z7594,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u1 Z819 1),Z4632,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5782 u42 42) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2606,(R Z7080 u16 16),Z2606,Z2606⟩,⟨Z3467,(R Z7758 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z5210 u87 87),Z1100,Z1100⟩,⟨(R u68 Z1854 68),(R Z6330 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z7343,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4206 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R (R Z5373 u42 42) u106 106),Z1300,Z1300⟩,⟨(R u57 Z2095 57),(R Z6686 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R Z7459 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4472 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5657 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6943 u16 16),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3256,Z7647,Z3256,Z3256⟩⟩,⟨⟨Z899,Z4718,Z899,Z899⟩,⟨(R u15 Z1573 15),Z5856,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2661,Z7183,Z2661,Z2661⟩,⟨Z3540,Z7806,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7848 u64 64),(R u1 Z12 1)⟩,⟨Z958,Z5086,Z958,Z958⟩,⟨(R u65 Z1698 65),(R Z6042 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2715,Z7227,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1136,(R (R Z5266 u87 87) u103 103),Z1136,Z1136⟩,⟨Z1928,Z6426,Z1928,Z1928⟩,⟨(R Z2885 u64 64),(R Z7400 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z436,(R Z4250 u87 87),Z436,Z436⟩,⟨Z1338,Z5429,Z1338,Z1338⟩,⟨Z2220,(R Z6786 u16 16),Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z7502,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4540 u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1498,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1498,Z1498⟩,⟨Z2418,Z6996,Z2418,Z2418⟩,⟨Z3352,Z7688,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5139 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),(R Z6166 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),Z7259,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨(R u32 Z1196 32),(R Z5299 u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1981,Z6526,Z1981,Z1981⟩,⟨Z2908,(R (R Z7422 u16 16) u64 64),Z2908,Z2908⟩⟩,⟨⟨Z517,Z4306,Z517,Z517⟩,⟨Z1374,Z5495,Z1374,Z1374⟩,⟨Z2240,(R Z6855 u64 64),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7556 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4581 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1533,(R (R Z5760 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7731 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5185,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R Z6294 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z7297 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4166,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1253 57),Z5334,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2047 48),Z6622,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2931 121),(R Z7444 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4368,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5545 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2319 u46 46),(R Z6916 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,(R Z7617 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1560 32),Z5792,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2610,(R Z7127 u64 64),Z2610,Z2610⟩,⟨Z3493,(R Z7767 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R Z5220 u87 87),Z1113,Z1113⟩,⟨(R u68 Z1862 68),Z6350,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),Z7356,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4213 u42 42) u87 87) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,(R (R Z5378 u42 42) u106 106),Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R Z6716 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7466 u16 16),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4476 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,(R (R Z5663 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,⟨Z3260,Z7654,Z3260,Z3260⟩⟩,⟨⟨Z911,(R Z5061 u87 87),Z911,Z911⟩,⟨(R (R Z1602 u79 79) u96 96),Z5864,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2666,(R Z7190 u16 16),Z2666,Z2666⟩,⟨Z3566,Z7818,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u87 87),Z5101,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z7238,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1150,(R (R (R Z5271 u42 42) u87 87) u106 106),Z1150,Z1150⟩,⟨(R Z1948 u46 46),Z6458,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2894,(R Z7405 u16 16),Z2894,Z2894⟩⟩,⟨⟨(R Z464 u42 42),Z4258,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,Z5452,Z1346,Z1346⟩,⟨Z2224,(R (R Z6792 u16 16) u64 64),Z2224,Z2224⟩,⟨(R u121 Z3038 121),Z7510,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4552 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1502 32),(R Z5723 u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7003,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3359,Z7694,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5149 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,Z6186,Z1782,Z1782⟩,⟨(R u117 Z2745 117),Z7275,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,(R Z3930 u103 103),Z264,Z264⟩,⟨Z1221,(R Z5308 u87 87),Z1221,Z1221⟩,⟨Z1990,Z6546,Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R Z7428 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4314,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨(R u60 Z2250 60),(R Z6877 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7576,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4585 u42 42) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1543 78),(R (R Z5766 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2560,(R Z7069 u16 16),Z2560,Z2560⟩,⟨Z3427,(R Z7740 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5192,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z6306 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),(R Z7304 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5353 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z6642,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R Z7450 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4382 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5550 u42 42) u106 106),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u110 Z2323 110),(R Z6931 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R Z3235 u64 64),Z7633,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z879,Z4690,Z879,Z879⟩,⟨(R u15 Z1565 15),Z5807,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2634,Z7146,Z2634,Z2634⟩,⟨Z3501,Z7782,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R Z5234 u87 87),Z1119,Z1119⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z7364,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4222 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨(R Z2131 u106 106),Z6745,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2977 121),(R Z7474 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4507,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1471,(R (R Z5668 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z6970 u64 64),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7666 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z916,(R Z5065 u87 87),Z916,Z916⟩,⟨(R u32 Z1608 32),Z5923,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u60 Z2674 60),(R Z7194 u16 16),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3575,Z7824,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5106,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1736 u42 42),(R Z6110 u16 16),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2726 53),(R Z7247 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R (R (R Z5276 u42 42) u87 87) u106 106),Z1155,Z1155⟩,⟨Z1957,Z6474,Z1957,Z1957⟩,⟨Z2900,(R Z7411 u16 16),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4274 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R (R Z5467 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2232,Z6815,Z2232,Z2232⟩,⟨(R u60 Z3072 60),Z7526,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4566 u42 42) u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1509,(R Z5731 u103 103),Z1509,Z1509⟩,⟨(R u48 Z2459 48),(R Z7015 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3376,Z7702,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5155 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,Z6206,Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z7282 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z4126,Z281,Z281⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5317 u42 42) u106 106),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2003,Z6570,Z2003,Z2003⟩,⟨(R u57 Z2920 57),(R Z7434 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨(R (R Z2290 u106 106) u112 112),Z6898,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3180 u64 64),Z7582,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4604,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R Z1548 u96 96),(R (R Z5777 u42 42) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2585,(R Z7073 u16 16),Z2585,Z2585⟩,⟨Z3445,Z7749,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z5204 u87 87),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R Z6316 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),Z7332,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4192 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6654,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R Z7454 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4414,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1422,Z5575,Z1422,Z1422⟩,⟨(R u110 Z2330 110),(R Z6936 u16 16),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3245,Z7641,Z3245,Z3245⟩⟩,⟨⟨Z888,Z4704,Z888,Z888⟩,⟨(R u15 Z1569 15),Z5833,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2648,(R Z7166 u64 64),Z2648,Z2648⟩,⟨Z3531,(R Z7795 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3829,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R Z5256 u87 87),Z1125,Z1125⟩,⟨(R u117 Z1903 117),(R Z6398 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),Z7383,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4231 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5403,Z1328,Z1328⟩,⟨Z2196,(R Z6764 u16 16),Z2196,Z2196⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7480 u16 16),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4515 u42 42) u103 103) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1481,Z5693,Z1481,Z1481⟩,⟨(R u48 Z2409 48),Z6976,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7676,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z930,(R Z5072 u87 87),Z930,Z930⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5970 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u60 Z2681 60),(R Z7199 u16 16),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3593,(R Z7832 u64 64),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨Z945,Z5079,Z945,Z945⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2704,Z7216,Z2704,Z2704⟩⟩,⟨⟨Z175,Z3841,Z175,Z175⟩,⟨Z1131,(R (R Z5262 u87 87) u103 103),Z1131,Z1131⟩,⟨(R Z1919 u103 103),Z6414,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2880 u64 64),(R Z7396 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4240 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,Z5414,Z1335,Z1335⟩,⟨Z2216,(R Z6783 u16 16),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R (R Z7488 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4536 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1495,Z1495⟩,⟨Z2415,Z6989,Z2415,Z2415⟩,⟨Z3339,Z7685,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5134,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u53 Z2736 53),Z7254,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u32 Z1190 32),(R Z5290 u87 87),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u110 Z1968 110),Z6498,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2905,(R Z7417 u16 16),Z2905,Z2905⟩⟩,⟨⟨(R u15 Z500 15),Z4292,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1370,Z5473,Z1370,Z1370⟩,⟨Z2237,Z6843,Z2237,Z2237⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4572 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1525 u14 14),(R (R Z5756 u42 42) u106 106),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z7028,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3413,(R Z7722 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5168,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1817 u103 103),(R Z6230 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7293 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4149 u42 42) u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1242 57),(R Z5329 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2038 48),Z6606,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2928 57),(R Z7441 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4362,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1391,(R Z5541 u103 103),Z1391,Z1391⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,⟨(R u110 Z3198 110),(R Z7596 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4634,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),(R (R Z5784 u42 42) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2607,(R (R Z7081 u16 16) u64 64),Z2607,Z2607⟩,⟨Z3488,Z7760,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3791,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,(R (R Z5211 u87 87) u103 103),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z6338 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z7344,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4210 u87 87) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R (R Z5374 u42 42) u106 106),Z1302,Z1302⟩,⟨(R u57 Z2100 57),(R Z6706 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,(R (R Z7460 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4473 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1444 u124 124),(R Z5658 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6944 u16 16),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3257,Z7649,Z3257,Z3257⟩⟩,⟨⟨Z901,Z4730,Z901,Z901⟩,⟨Z1592,Z5858,Z1592,Z1592⟩,⟨Z2662,(R Z7187 u64 64),Z2662,Z2662⟩,⟨Z3542,(R Z7807 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7852 u64 64),(R u1 Z14 1)⟩,⟨(R Z964 u87 87),Z5087,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u65 Z1700 65),Z6066,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u124 124),Z7228,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z5267 u87 87) u103 103),Z1137,Z1137⟩,⟨Z1931,Z6442,Z1931,Z1931⟩,⟨Z2891,(R Z7401 u16 16),Z2891,Z2891⟩⟩,⟨⟨Z440,(R Z4252 u87 87),Z440,Z440⟩,⟨Z1339,Z5430,Z1339,Z1339⟩,⟨Z2221,(R Z6787 u16 16),Z2221,Z2221⟩,⟨(R u57 Z3015 57),Z7506,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4546 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1499,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1499,Z1499⟩,⟨(R u15 Z2420 15),Z6998,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,Z7690,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5144 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z6174 u16 16),Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z7260,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3885,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5301 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1982,(R Z6530 u64 64),Z1982,Z1982⟩,⟨Z2909,(R Z7423 u16 16),Z2909,Z2909⟩⟩,⟨⟨Z529,Z4308,Z529,Z529⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2241,Z6871,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7560 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4582 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1534 78),(R (R Z5762 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z7732 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5186,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),(R Z6298 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z7298 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,Z4172,Z334,Z334⟩,⟨(R u121 Z1265 121),Z5338,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2050 48),(R Z6626 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2932 121),(R Z7446 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4378 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),(R (R Z5546 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u46 46),(R Z6917 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3232 u64 64),Z7620,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4678,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5795,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2611,Z7134,Z2611,Z2611⟩,⟨Z3495,(R Z7768 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R Z5221 u87 87),Z1114,Z1114⟩,⟨(R u68 Z1863 68),Z6354,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z7357,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1314,(R (R Z5380 u42 42) u106 106),Z1314,Z1314⟩,⟨(R u121 Z2125 121),(R Z6730 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7467 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4498,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1450,(R (R Z5664 u42 42) u106 106),Z1450,Z1450⟩,⟨(R u48 Z2402 48),Z6953,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3261,Z7655,Z3261,Z3261⟩⟩,⟨⟨Z913,(R (R Z5062 u87 87) u103 103),Z913,Z913⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5865,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2667,(R Z7191 u16 16),Z2667,Z2667⟩,⟨Z3568,Z7820,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),Z5103,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1718,(R Z6098 u64 64),Z1718,Z1718⟩,⟨(R u53 Z2722 53),Z7239,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1151,Z1151⟩,⟨Z1951,Z6462,Z1951,Z1951⟩,⟨Z2895,(R Z7406 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4266,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1347,(R Z5462 u103 103),Z1347,Z1347⟩,⟨Z2226,Z6801,Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R Z7511 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4556 u42 42) u106 106),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1504 32),(R Z5724 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7004,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3372,(R Z7696 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5151 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,Z6190,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z7277 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z3935 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1224,(R Z5309 u87 87),Z1224,Z1224⟩,⟨Z1995,Z6562,Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R Z7429 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,(R Z4328 u103 103),Z543,Z543⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R u60 (R u48 Z2259 48) 60),(R Z6882 u64 64),(R u60 (R u48 Z2259 48) 60),(R u60 (R u48 Z2259 48) 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z4587 u42 42) u106 106),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1544,(R (R Z5767 u42 42) u106 106),Z1544,Z1544⟩,⟨Z2576,(R Z7070 u16 16),Z2576,Z2576⟩,⟨Z3428,Z7745,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1070 u87 87),(R (R Z5197 u87 87) u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1834 4),(R Z6310 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),(R Z7305 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5357,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6646,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R Z7451 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4383 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5557,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u110 Z2325 110),(R Z6933 u16 16),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3237,Z7634,Z3237,Z3237⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨Z1566,Z5809,Z1566,Z1566⟩,⟨Z2635,(R Z7157 u64 64),Z2635,Z2635⟩,⟨Z3505,(R Z7786 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z5247 u87 87) u103 103),Z1121,Z1121⟩,⟨(R u53 Z1874 53),Z6374,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z7365,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4224 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5393,Z1322,Z1322⟩,⟨Z2189,(R Z6747 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7476 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z644,Z4510,Z644,Z644⟩,⟨Z1473,(R (R Z5670 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u48 Z2406 48),Z6971,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7670,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z917,(R Z5068 u87 87),Z917,Z917⟩,⟨(R u32 Z1611 32),Z5954,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2675 60),(R Z7195 u16 16),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3577,Z7825,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5113,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1738 u42 42),Z6114,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),Z7248,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5277 u87 87),Z1182,Z1182⟩,⟨(R u110 Z1959 110),Z6486,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2901,(R Z7412 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4275 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1364,(R (R Z5468 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2233,Z6824,Z2233,Z2233⟩,⟨(R (R u60 Z3073 60) u64 64),Z7528,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4567 u42 42) u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1511 32),(R Z5748 u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z7021 u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3378,(R Z7704 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5156 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u103 103),Z6210,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2752 117),Z7284,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4128,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5318,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2030,Z6577,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7435 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4346,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1387,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1387,Z1387⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6900 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7583,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z811,Z4608,Z811,Z811⟩,⟨Z1553,(R (R Z5778 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2600,(R Z7076 u16 16),Z2600,Z2600⟩,⟨Z3460,Z7751,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z5206 u87 87),Z1090,Z1090⟩,⟨(R u68 Z1848 68),(R Z6318 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z7333,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4194 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5364 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6666,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),(R Z7455 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,Z4418,Z595,Z595⟩,⟨Z1423,Z5583,Z1423,Z1423⟩,⟨Z2339,(R Z6937 u16 16),Z2339,Z2339⟩,⟨Z3246,(R Z7642 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z892,Z4706,Z892,Z892⟩,⟨(R u15 Z1570 15),Z5834,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2649,(R Z7171 u64 64),Z2649,Z2649⟩,⟨Z3534,(R Z7796 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,(R Z5257 u87 87),Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z6402,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),Z7385,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4232 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z5404,Z1329,Z1329⟩,⟨Z2198,(R Z6779 u16 16),Z2198,Z2198⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7481 u16 16),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,Z5694,Z1484,Z1484⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6979,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨Z3317,(R Z7677 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z935,Z5074,Z935,Z935⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5974,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2689,(R Z7200 u16 16),Z2689,Z2689⟩,⟨Z3594,Z7834,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R Z7842 u64 64),(R u1 Z9 1)⟩,⟨Z947,Z5080,Z947,Z947⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2713 u124 124),Z7221,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R (R Z5263 u87 87) u103 103),Z1134,Z1134⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨(R Z2881 u64 64),(R Z7398 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4246 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,Z5417,Z1336,Z1336⟩,⟨Z2217,(R Z6784 u16 16),Z2217,Z2217⟩,⟨(R u57 Z3012 57),Z7495,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4537 u103 103),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1496,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1496,Z1496⟩,⟨(R u15 Z2416 15),(R Z6991 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3341,(R Z7686 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5137,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z6146,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),Z7255,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5291 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u110 Z1970 110),Z6502,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2906,(R Z7420 u16 16),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z506 15),Z4296,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7554,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4574 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1531,(R (R Z5757 u42 42) u106 106),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z7724,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5170,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R Z6234 u16 16),Z1818,Z1818⟩,⟨(R u53 Z2757 53),(R Z7295 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4150 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1245 57),(R (R Z5330 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2044 48),Z6610,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2929 57),(R Z7442 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4364,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R (R Z5542 u42 42) u106 106),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z6912,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3200 110),Z7599,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),(R (R Z5785 u42 42) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2608,Z7112,Z2608,Z2608⟩,⟨Z3489,(R Z7762 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R (R (R Z5212 u42 42) u87 87) u106 106),Z1105,Z1105⟩,⟨(R u68 Z1859 68),(R Z6342 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z7350,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4211 u87 87) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5376 u42 42) u106 106),Z1305,Z1305⟩,⟨(R u57 Z2102 57),(R Z6708 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7462 u16 16),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4474 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5661 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R (R Z6945 u16 16) u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3258,Z7650,Z3258,Z3258⟩⟩,⟨⟨Z903,Z4732,Z903,Z903⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5859,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2663,(R Z7188 u16 16),Z2663,Z2663⟩,⟨Z3543,Z7810,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u87 87),(R (R Z5092 u42 42) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u65 Z1703 65),Z6070,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2717 u124 124),Z7232,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R (R Z5268 u42 42) u87 87) u106 106),Z1141,Z1141⟩,⟨Z1937,(R Z6446 u64 64),Z1937,Z1937⟩,⟨Z2892,(R Z7402 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R Z461 u14 14),Z4254,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,(R (R Z5444 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2222,(R Z6790 u16 16),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z7507,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4548 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1500,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1500,Z1500⟩,⟨(R u15 Z2421 15),Z6999,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,Z7691,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5146 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨(R u117 Z2742 117),Z7262,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3886,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5302 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,Z6534,Z1984,Z1984⟩,⟨Z2910,(R Z7424 u16 16),Z2910,Z2910⟩⟩,⟨⟨Z535,Z4310,Z535,Z535⟩,⟨Z1376,Z5502,Z1376,Z1376⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7567,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4583 u42 42) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1535,(R (R Z5763 u42 42) u106 106),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7038 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7736,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5188,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),(R Z6302 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z7301 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4174,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,Z6630,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R Z7447 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4380 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u60 Z1398 60),(R (R Z5547 u42 42) u106 106),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2321,Z6926,Z2321,Z2321⟩,⟨(R Z3233 u64 64),Z7621,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z859,Z4686,Z859,Z859⟩,⟨(R u32 Z1562 32),Z5802,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,(R Z7136 u64 64),Z2613,Z2613⟩,⟨Z3498,(R Z7775 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1115,Z1115⟩,⟨(R u68 Z1864 68),Z6358,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),Z7359,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R (R (R Z4215 u42 42) u87 87) u106 106),Z384,Z384⟩,⟨Z1315,(R (R Z5381 u42 42) u106 106),Z1315,Z1315⟩,⟨(R u121 Z2126 121),(R Z6733 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z7471 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4500,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,(R (R Z5666 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u48 Z2403 48),(R Z6958 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3263,(R Z7659 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z914,(R (R (R Z5063 u42 42) u87 87) u106 106),Z914,Z914⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5868,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u60 Z2668 60),(R Z7192 u16 16),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3572,Z7821,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5104 u103 103),Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z6100 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2724 53),Z7242,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R (R Z5273 u42 42) u87 87) u106 106),Z1153,Z1153⟩,⟨(R u110 Z1952 110),Z6466,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2896,(R Z7408 u16 16),Z2896,Z2896⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4270 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1349,(R (R Z5464 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2228,Z6803,Z2228,Z2228⟩,⟨(R u121 Z3040 121),Z7520,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4558 u42 42) u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1505,(R Z5728 u103 103),Z1505,Z1505⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7006,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5152 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,Z6194,Z1790,Z1790⟩,⟨(R u117 Z2748 117),Z7278,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4122 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5312 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1998,(R Z6566 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2917 57),(R Z7431 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4330 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,(R Z5521 u103 103),Z1384,Z1384⟩,⟨(R u60 (R u48 Z2261 48) 60),(R Z6886 u16 16),(R u60 (R u48 Z2261 48) 60),(R u60 (R u48 Z2261 48) 60)⟩,⟨Z3158,Z7579,Z3158,Z3158⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R Z4588 u42 42) u106 106),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u78 Z1545 78),(R (R Z5774 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2581,(R Z7071 u16 16),Z2581,Z2581⟩,⟨Z3430,Z7746,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3764,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R (R (R Z5198 u42 42) u87 87) u106 106),Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R Z6312 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2781 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4188,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z5359,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6649 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),(R (R Z7452 u16 16) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5564,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u110 Z2326 110),(R Z6934 u16 16),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3243,Z7637,Z3243,Z3243⟩⟩,⟨⟨Z885,Z4694,Z885,Z885⟩,⟨(R u15 Z1567 15),Z5812,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2639,Z7160,Z2639,Z2639⟩,⟨Z3527,Z7788,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R (R (R Z5248 u42 42) u87 87) u106 106),Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z6378,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z7367,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4229 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z5395,Z1325,Z1325⟩,⟨Z2193,(R Z6749 u16 16),Z2193,Z2193⟩,⟨(R u121 Z2981 121),(R Z7477 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,Z4512,Z645,Z645⟩,⟨Z1474,(R (R Z5671 u42 42) u106 106),Z1474,Z1474⟩,⟨(R u48 Z2407 48),Z6972,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7672 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z924,(R Z5069 u87 87),Z924,Z924⟩,⟨(R u32 Z1617 32),Z5962,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u60 Z2677 60),(R Z7196 u16 16),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3589,Z7830,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5114,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z6122,Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z7250,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3878,Z225,Z225⟩,⟨(R u32 Z1184 32),(R Z5281 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u110 Z1961 110),(R Z6490 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2902,(R Z7413 u16 16),Z2902,Z2902⟩⟩,⟨⟨(R Z490 u106 106),Z4282,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1366,(R (R Z5469 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2234,Z6826,Z2234,Z2234⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7530 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4568 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1513 32),(R Z5749 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z7024,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3380,Z7706,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z5160,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u103 103),Z6214,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,Z7285,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z295 15),Z4132,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1234 u96 96),Z5319,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u48 Z2032 48),Z6594,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2922 57),(R Z7436 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4348,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,(R Z5533 u103 103),Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6902 u16 16),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7586,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1554 32),(R (R Z5779 u42 42) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2601,(R Z7077 u16 16),Z2601,Z2601⟩,⟨Z3462,(R Z7753 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R Z5207 u87 87),Z1093,Z1093⟩,⟨(R u68 Z1851 68),(R Z6322 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),Z7337,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4196 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5368 u103 103),Z1288,Z1288⟩,⟨(R Z2082 u112 112),(R Z6670 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7456 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨(R Z1441 u96 96),Z5586,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2347,(R Z6940 u16 16),Z2347,Z2347⟩,⟨Z3247,Z7643,Z3247,Z3247⟩⟩,⟨⟨Z895,Z4708,Z895,Z895⟩,⟨Z1571,Z5837,Z1571,Z1571⟩,⟨Z2659,(R Z7173 u16 16),Z2659,Z2659⟩,⟨Z3536,(R Z7802 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z6406,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z7387 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4234 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨Z2204,(R Z6780 u16 16),Z2204,Z2204⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7482 u16 16) u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4520 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1485,Z5703,Z1485,Z1485⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z6981 u64 64),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3319,Z7679,Z3319,Z3319⟩⟩,⟨⟨Z938,Z5076,Z938,Z938⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5982,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2693,(R (R Z7201 u16 16) u64 64),Z2693,Z2693⟩,⟨Z3595,Z7835,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7847 u64 64),(R u1 Z11 1)⟩,⟨Z952,Z5084,Z952,Z952⟩,⟨(R u65 Z1694 65),(R Z6026 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2714 u124 124),Z7224,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z5264 u87 87) u103 103),Z1135,Z1135⟩,⟨Z1925,Z6422,Z1925,Z1925⟩,⟨(R Z2883 u64 64),(R Z7399 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4248 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5421 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2219,(R Z6785 u16 16),Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7501,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4538 u103 103),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1497,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1497,Z1497⟩,⟨(R u15 Z2417 15),Z6995,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3351,(R Z7687 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),Z6162,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7256 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5298 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1973,Z6510,Z1973,Z1973⟩,⟨Z2907,(R Z7421 u16 16),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z512 15),Z4298,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨Z2239,(R Z6847 u64 64),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7555,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4576 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u78 Z1532 78),(R (R Z5759 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R Z7726 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z5171,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),Z6262,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z7296 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4151 u42 42) u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1248 57),Z5332,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2045 48),Z6618,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2930 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4366,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,(R (R Z5543 u42 42) u106 106),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z6914,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3206,(R Z7604 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5788 u42 42) u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2609,(R Z7117 u64 64),Z2609,Z2609⟩,⟨Z3491,Z7766,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3797,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,(R Z5213 u87 87),Z1108,Z1108⟩,⟨(R u68 Z1860 68),(R (R Z6346 u16 16) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R Z7352 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4212 u87 87) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z5377 u42 42) u106 106),Z1310,Z1310⟩,⟨(R u121 Z2121 121),(R Z6710 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7463 u16 16),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4475 u42 42) u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5662 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6947,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3259,(R Z7651 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z908,(R Z5057 u87 87),Z908,Z908⟩,⟨(R (R Z1601 u87 87) u96 96),Z5862,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2665,(R Z7189 u16 16),Z2665,Z2665⟩,⟨Z3550,(R Z7811 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,Z5093,Z967,Z967⟩,⟨Z1706,Z6077,Z1706,Z1706⟩,⟨(R Z2718 u124 124),(R Z7237 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1146,Z1146⟩,⟨(R Z1945 u46 46),Z6454,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2893,(R Z7404 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4256,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨Z2223,(R Z6791 u16 16),Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z7509,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4550 u103 103),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1501 32),(R Z5717 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2439,(R Z7000 u64 64),Z2439,Z2439⟩,⟨Z3357,Z7692,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨(R u68 Z1004 68),(R (R Z5148 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1779,Z6182,Z1779,Z1779⟩,⟨(R u117 Z2744 117),(R Z7264 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3914,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1205,(R Z5303 u87 87),Z1205,Z1205⟩,⟨Z1986,Z6538,Z1986,Z1986⟩,⟨Z2911,(R Z7425 u16 16),Z2911,Z2911⟩⟩,⟨⟨(R Z540 u79 79),Z4312,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1377,Z5504,Z1377,Z1377⟩,⟨(R u60 (R u48 Z2248 48) 60),Z6875,(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7572,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4584 u42 42) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u78 Z1536 78),(R (R Z5764 u42 42) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7738,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5189,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R Z6304 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),(R Z7302 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4175,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5352 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6634,Z2068,Z2068⟩,⟨(R u121 Z2934 121),(R Z7448 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4381 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1399 32),(R (R Z5549 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u110 Z2322 110),Z6927,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R Z3234 u64 64),(R Z7622 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5805,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2623,(R Z7144 u64 64),Z2623,Z2623⟩,⟨Z3500,(R Z7781 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3809,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R Z5233 u87 87),Z1118,Z1118⟩,⟨Z1865,Z6362,Z1865,Z1865⟩,⟨(R u53 Z2818 53),(R Z7361 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4220 u87 87),Z387,Z387⟩,⟨Z1316,Z5382,Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6740,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R (R Z7473 u16 16) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4506,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,(R (R Z5667 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u48 Z2404 48),Z6968,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3292,Z7664,Z3292,Z3292⟩⟩,⟨⟨Z915,(R Z5064 u87 87),Z915,Z915⟩,⟨(R u32 Z1607 32),Z5871,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u60 Z2671 60),(R Z7193 u16 16),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3574,(R Z7822 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R (R Z5105 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z6102,Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z7245,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R (R Z5275 u42 42) u87 87) u106 106),Z1154,Z1154⟩,⟨(R u110 Z1955 110),Z6470,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2899,(R (R Z7410 u16 16) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z467 78),(R Z4272 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,(R (R Z5465 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2230,(R Z6805 u64 64),Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R Z7521 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4560 u42 42) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1507,(R Z5730 u103 103),Z1507,Z1507⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z7008 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3375,Z7700,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5153 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,Z6202,Z1799,Z1799⟩,⟨(R u117 Z2750 117),Z7280,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,(R Z4124 u87 87),Z277,Z277⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5316 u103 103),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2001,(R Z6568 u64 64),Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4332 u42 42) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1385,(R (R Z5522 u42 42) u106 106),Z1385,Z1385⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6895,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7581,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4592,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u78 Z1546 78),(R (R Z5775 u42 42) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2582,(R Z7072 u16 16),Z2582,Z2582⟩,⟨Z3441,(R Z7747 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5200 u87 87),Z1087,Z1087⟩,⟨(R u4 Z1837 4),(R Z6314 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z7309,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4190 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),Z5361,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u103 103),(R Z6650 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2939 121),(R Z7453 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5565,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u110 Z2328 110),(R Z6935 u16 16),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3244,Z7640,Z3244,Z3244⟩⟩,⟨⟨Z887,Z4696,Z887,Z887⟩,⟨Z1568,Z5827,Z1568,Z1568⟩,⟨Z2646,Z7164,Z2646,Z2646⟩,⟨Z3528,(R Z7790 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R Z5249 u87 87),Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z6394,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R Z7369 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4230 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5396,Z1326,Z1326⟩,⟨Z2194,(R Z6763 u64 64),Z2194,Z2194⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7478 u16 16) u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4513 u42 42) u103 103) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,Z5683,Z1476,Z1476⟩,⟨(R u48 (R u15 Z2408 15) 48),Z6973,(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7675,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z928,(R Z5071 u87 87),Z928,Z928⟩,⟨(R (R u32 Z1628 32) u64 64),Z5966,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u60 Z2680 60),(R Z7197 u16 16),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3591,(R Z7831 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R Z5128 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z6126,Z1750,Z1750⟩,⟨(R u53 Z2732 53),Z7251,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨Z1186,(R Z5283 u87 87),Z1186,Z1186⟩,⟨Z1962,(R Z6492 u64 64),Z1962,Z1962⟩,⟨Z2903,(R Z7414 u16 16),Z2903,Z2903⟩⟩,⟨⟨Z493,Z4284,Z493,Z493⟩,⟨Z1368,(R (R Z5471 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2235,Z6827,Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7538 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4569 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1515 32),(R (R Z5753 u42 42) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z7025,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3382,(R Z7717 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,Z5161,Z1018,Z1018⟩,⟨Z1815,Z6222,Z1815,Z1815⟩,⟨(R u53 Z2754 53),(R Z7286 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4134,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨Z2033,(R Z6600 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7438 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4352,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R Z5534 u103 103),Z1389,Z1389⟩,⟨(R (R Z2293 u112 112) u124 124),Z6904,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3183 u46 46),(R Z7587 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z817 1),Z4620,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1555 32),(R (R Z5781 u42 42) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2602,(R Z7079 u16 16),Z2602,Z2602⟩,⟨Z3465,Z7756,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R Z5208 u87 87),Z1098,Z1098⟩,⟨(R u68 Z1853 68),(R Z6326 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),(R Z7342 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4198 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z5371 u103 103),Z1299,Z1299⟩,⟨Z2083,Z6678,Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z7458 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4470 u103 103),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5653 u42 42) u103 103) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u110 Z2382 110),(R Z6941 u16 16),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3255,Z7646,Z3255,Z3255⟩⟩,⟨⟨Z897,Z4714,Z897,Z897⟩,⟨(R u15 Z1572 15),Z5855,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2660,Z7182,Z2660,Z2660⟩,⟨Z3538,Z7803,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z5259 u87 87) u103 103),Z1128,Z1128⟩,⟨(R u117 Z1914 117),Z6407,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,Z7389,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R Z4236 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1332,Z5408,Z1332,Z1332⟩,⟨Z2207,(R Z6781 u16 16),Z2207,Z2207⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7486 u16 16),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4524 u103 103),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1487,Z5704,Z1487,Z1487⟩,⟨Z2412,Z6983,Z2412,Z2412⟩,⟨Z3331,Z7680,Z3331,Z3331⟩⟩,⟨⟨Z941,(R Z5077 u103 103),Z941,Z941⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5990,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2698,Z7204,Z2698,Z2698⟩,⟨Z3596,(R Z7836 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31651 ok31651)
